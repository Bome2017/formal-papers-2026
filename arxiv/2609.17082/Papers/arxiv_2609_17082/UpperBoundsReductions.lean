module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.Prelims

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Communication Upper Bounds, Reductions, and Exact Equality Bounds (§1, §2.2, §3)

This module formalizes the deterministic and probabilistic protocols, local polynomial reductions,
and fooling-set lower bounds of Section 3 (together with Theorems 1.2 & 1.3 and Example 2.10) of
`arXiv:2609.17082` under standard Lean axioms:

* **General protocol infrastructure & local polynomial reductions**:
  coordinate-broadcast $2n$ upper bounds (`dccReal_thresholdSetXY_le`,
  `dccReal_strictThresholdSetXY_le`, `dccReal_zeroSetXY_le`, `dccField_zeroSetXY_le`,
  `dccReal_exactEqualitySet_le`, `dccField_exactEqualitySet_le`), embedding of zero-test protocols
  over $\mathbb{R}$ into sign-branching protocols (`dccReal_le_dccField`, `pccReal_le_pccField`),
  $\mathrm{PCC} \le \mathrm{DCC}$ (`pccReal_le_dccReal`, `pccField_le_dccField`), and local
  polynomial pullbacks (`dccReal_preimage_le`, `pccReal_preimage_le`, `dccField_preimage_le`,
  `pccField_preimage_le`).
* **Example 2.10 (`main.tex:528-552`)**:
  `pccField_exactEqualitySet_le_two`, `pccReal_exactEqualitySet_le_two`,
  `pccComplex_exactEqualitySet_le_two` ($\mathrm{PCC}_{\mathbb{F}}(V(X - Y)) \le 2$).
* **Observation 3.1 (`obs:eq-integers`, `main.tex:567-627`)**:
  injective Cantor integer encoding polynomial `cantorIntPoly` and exact complexity
  `dccRealOn_intPromise_exactEqualitySet` & `dccComplexOn_intPromise_exactEqualitySet` ($= 2$ for
  $n \ge 1$).
* **Observation 3.2 (`obs:unordered-equality`, `main.tex:633-685`)**:
  Vieta elementary symmetric characterization `mem_unorderedEqualitySet_iff_esymm` and reductions
  `dccField_unorderedEqualitySet_le`, `pccField_unorderedEqualitySet_le`,
  `dccReal_unorderedEqualitySet_le`, `pccReal_unorderedEqualitySet_le`, yielding
  $\mathrm{PCC}_{\mathbb{F}}(V(\mathsf{UEQ}_n)) \le 2$.
* **Lemmas 3.3 & 3.4, Theorem 1.3 (`thm:deterministic-equality`), and Theorem 3.5
  (`thm:deterministic-unordered-equality`, `main.tex:221-227, 692-799`)**:
  common accepting path (`exists_common_path_real`, `exists_common_path_complex`), message
  injectivity (`injOn_aliceMsgs_bobMsgs_real`, `injOn_aliceMsgs_bobMsgs_complex`), and exact bounds
  $\mathrm{DCC}_{\mathbb{F}}(V(X - Y)) = 2n$ and $\mathrm{DCC}_{\mathbb{F}}(V(\mathsf{UEQ}_n)) = 2n$
  for $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$.
* **Observation 3.6, Theorem 3.7, Proposition 3.8, Theorem 3.9, and Theorem 1.2
  (`main.tex:200-203, 814-993`)**:
  sparse-difference lower bound $\mathrm{DCC}_{\mathbb{F}}(V(\mathsf{SD}_{n,k})) \ge 2(n - k)$,
  Kayal's multipoint evaluation determinant criterion (`kayal_evaluation_criterion`), and randomized
  protocol $\mathrm{PCC}_{\mathbb{F}}(V(\mathsf{SD}_{n,k})) \le 2k + 2$.
* **Observation 3.10 (`obs:bilinear-inner-product-equivalence`, `main.tex:1021-1096`)**:
  exact rank-$r$ equivalence between $\mathsf{BF}_{n,A}$ and $\mathsf{IP}_r$ over $\mathbb{R}$ and
  $\mathbb{C}$.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators _root_.Matrix
open Set Polynomial MvPolynomial

/-! ### Basic inequalities, zero-test-to-real embedding, and polynomial pullbacks -/

/-- Witness bound for `dccReal`. -/
theorem dccReal_le_of_recognizes {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (C : RealDetProtocol n) (hC : C.recognizes S) :
    dccReal S ≤ (C.cost : ℕ∞) :=
  iInf₂_le C hC

/-- Witness bound for `dccRealOn`. -/
theorem dccRealOn_le_of_recognizesOn {n : ℕ} {P S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (C : RealDetProtocol n) (hC : C.recognizesOn P S) :
    dccRealOn P S ≤ (C.cost : ℕ∞) :=
  iInf₂_le C hC

/-- Witness bound for `pccReal`. -/
theorem pccReal_le_of_recognizes {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    (P : RealProbProtocol n) (hP : P.recognizesBoundedError S) :
    pccReal S ≤ (P.cost : ℕ∞) :=
  iInf₂_le P hP

/-- Witness bound for `dccField`. -/
theorem dccField_le_of_recognizes {F : Type*} [CommSemiring F] {n : ℕ}
    {S : Set ((Fin n → F) × (Fin n → F))}
    (C : ZeroTestDetProtocol F n) (hC : C.recognizes S) :
    dccField S ≤ (C.cost : ℕ∞) :=
  iInf₂_le C hC

/-- Witness bound for `dccFieldOn`. -/
theorem dccFieldOn_le_of_recognizesOn {F : Type*} [CommSemiring F] {n : ℕ}
    {P S : Set ((Fin n → F) × (Fin n → F))}
    (C : ZeroTestDetProtocol F n) (hC : C.recognizesOn P S) :
    dccFieldOn P S ≤ (C.cost : ℕ∞) :=
  iInf₂_le C hC

/-- Witness bound for `pccField`. -/
theorem pccField_le_of_recognizes {F : Type*} [CommSemiring F] {n : ℕ}
    {S : Set ((Fin n → F) × (Fin n → F))}
    (P : ZeroTestProbProtocol F n) (hP : P.recognizesBoundedError S) :
    pccField S ≤ (P.cost : ℕ∞) :=
  iInf₂_le P hP

/-- Every deterministic real protocol is a point-mass probabilistic protocol of the same cost:
$\mathrm{PCC}_{\mathbb{R}}(S) \le \mathrm{DCC}_{\mathbb{R}}(S)$. -/
theorem pccReal_le_dccReal {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    pccReal S ≤ dccReal S := by
  refine le_iInf₂ fun C hC ↦ ?_
  let P : RealProbProtocol n :=
    { numProtocols := 1
      protocols := fun _ ↦ C
      weights := fun _ ↦ 1
      weights_pos := fun _ ↦ one_pos
      sum_weights := by simp }
  have hcost : P.cost = C.cost := by simp [P]
  rw [← hcost]
  refine pccReal_le_of_recognizes P fun u ↦ ?_
  simp only [P, Fin.sum_univ_one, hC u, iff_self, ↓reduceIte]
  norm_num

/-- Every deterministic zero-test protocol is a point-mass probabilistic protocol of the same cost:
$\mathrm{PCC}_{\mathbb{F}}(S) \le \mathrm{DCC}_{\mathbb{F}}(S)$. -/
theorem pccField_le_dccField {F : Type*} [CommSemiring F] {n : ℕ}
    (S : Set ((Fin n → F) × (Fin n → F))) :
    pccField S ≤ dccField S := by
  refine le_iInf₂ fun C hC ↦ ?_
  let P : ZeroTestProbProtocol F n :=
    { numProtocols := 1
      protocols := fun _ ↦ C
      weights := fun _ ↦ 1
      weights_pos := fun _ ↦ one_pos
      sum_weights := by simp }
  have hcost : P.cost = C.cost := by simp [P]
  rw [← hcost]
  refine pccField_le_of_recognizes P fun u ↦ ?_
  simp only [P, Fin.sum_univ_one, hC u, iff_self, ↓reduceIte]
  norm_num

/-- Canonical embedding of a real zero-test protocol tree `{= 0, ≠ 0}` into a sign-branching
`RealProtocolTree` `{< 0, = 0, > 0}` by routing both `< 0` and `> 0` to `nonzeroChild`. -/
@[expose] def ZeroTestProtocolTree.toReal {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestProtocolTree ℝ n m → RealProtocolTree n m
  | _, .leaf acc => .leaf acc
  | _, .node sp msg test zC nzC => .node sp msg test nzC.toReal zC.toReal nzC.toReal

@[simp]
theorem ZeroTestProtocolTree.cost_toReal {n m : ℕ} (T : ZeroTestProtocolTree ℝ n m) :
    T.toReal.cost = T.cost := by
  induction T with
  | leaf _ => rfl
  | node _ _ _ zC nzC ihz ihnz =>
    simp only [toReal, RealProtocolTree.cost_node, ZeroTestProtocolTree.cost_node, ihz, ihnz]
    omega

@[simp]
theorem ZeroTestProtocolTree.evalFrom_toReal {n m : ℕ} (T : ZeroTestProtocolTree ℝ n m)
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    T.toReal.evalFrom tr u = T.evalFrom tr u := by
  induction T with
  | leaf _ => rfl
  | node sp msg test zC nzC ihz ihnz =>
    cases sp <;>
    · simp only [toReal, RealProtocolTree.evalFrom_node, ZeroTestProtocolTree.evalFrom_node]
      split_ifs with hlt heq0
      · exact absurd heq0 (ne_of_lt hlt)
      · exact ihnz _
      · exact ihz _
      · exact ihnz _

/-- Over $\mathbb{R}$, sign-branching protocols are at least as concise as zero-test protocols:
`dccReal S ≤ dccField S`. -/
theorem dccReal_le_dccField {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    dccReal S ≤ dccField S := by
  refine le_iInf₂ fun C hC ↦ ?_
  rw [← ZeroTestProtocolTree.cost_toReal C]
  refine dccReal_le_of_recognizes C.toReal fun u ↦ ?_
  rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0, ZeroTestProtocolTree.evalFrom_toReal,
    ← ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  exact hC u

/-- Promise version of `dccReal_le_dccField`. -/
theorem dccRealOn_le_dccFieldOn {n : ℕ} (P S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    dccRealOn P S ≤ dccFieldOn P S := by
  refine le_iInf₂ fun C hC ↦ ?_
  rw [← ZeroTestProtocolTree.cost_toReal C]
  refine dccRealOn_le_of_recognizesOn C.toReal fun u hu ↦ ?_
  rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0, ZeroTestProtocolTree.evalFrom_toReal,
    ← ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  exact hC u hu

/-- Probabilistic version of `dccReal_le_dccField`: `pccReal S ≤ pccField S`. -/
theorem pccReal_le_pccField {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    pccReal S ≤ pccField S := by
  refine le_iInf₂ fun P hP ↦ ?_
  let PR : RealProbProtocol n :=
    { numProtocols := P.numProtocols
      protocols := fun i ↦ (P.protocols i).toReal
      weights := P.weights
      weights_pos := P.weights_pos
      sum_weights := P.sum_weights }
  have hcost : PR.cost ≤ P.cost := by
    rw [RealProbProtocol.cost_le_iff]
    intro i
    simp only [PR, ZeroTestProtocolTree.cost_toReal]
    exact (ZeroTestProbProtocol.cost_le_iff P P.cost).mp le_rfl i
  refine (pccReal_le_of_recognizes PR fun u ↦ ?_).trans (by exact_mod_cast hcost)
  have heq (i : Fin P.numProtocols) :
      RealDetProtocol.eval (P.protocols i).toReal u = (P.protocols i).eval u := by
    rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0, ZeroTestProtocolTree.evalFrom_toReal,
      ← ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  refine (hP u).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [PR]
  by_cases h : (P.protocols i).eval u = true ↔ u ∈ S <;> simp [h, heq i]

/-- Local polynomial pair map $(X, Y) \mapsto (\varphi_X(X), \varphi_Y(Y))$. -/
@[expose] noncomputable def evalPolyPair {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F)
    (u : (Fin n → F) × (Fin n → F)) : (Fin r → F) × (Fin r → F) :=
  (fun i ↦ MvPolynomial.eval u.1 (φX i), fun j ↦ MvPolynomial.eval u.2 (φY j))

@[simp]
theorem evalPolyPair_fst {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) (u : (Fin n → F) × (Fin n → F)) (i : Fin r) :
    (evalPolyPair φX φY u).1 i = MvPolynomial.eval u.1 (φX i) :=
  rfl

@[simp]
theorem evalPolyPair_snd {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) (u : (Fin n → F) × (Fin n → F)) (j : Fin r) :
    (evalPolyPair φX φY u).2 j = MvPolynomial.eval u.2 (φY j) :=
  rfl

@[simp]
theorem eval_evalPolyPair_fst {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) (u : (Fin n → F) × (Fin n → F))
    (msg : MvPolynomial (Fin r) F) :
    MvPolynomial.eval (evalPolyPair φX φY u).1 msg =
      MvPolynomial.eval u.1 (MvPolynomial.aeval φX msg) := by
  induction msg using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X]; simp

@[simp]
theorem eval_evalPolyPair_snd {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) (u : (Fin n → F) × (Fin n → F))
    (msg : MvPolynomial (Fin r) F) :
    MvPolynomial.eval (evalPolyPair φX φY u).2 msg =
      MvPolynomial.eval u.2 (MvPolynomial.aeval φY msg) := by
  induction msg using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X]; simp

/-- Pullback of a `RealProtocolTree` along local polynomial maps $(\varphi_X, \varphi_Y)$. -/
@[expose] noncomputable def RealProtocolTree.pullback {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) ℝ) :
    ∀ {m : ℕ}, RealProtocolTree r m → RealProtocolTree n m
  | _, .leaf acc => .leaf acc
  | _, .node .alice msg test ltC eqC gtC =>
    .node .alice (MvPolynomial.aeval φX msg) test
      (ltC.pullback φX φY) (eqC.pullback φX φY) (gtC.pullback φX φY)
  | _, .node .bob msg test ltC eqC gtC =>
    .node .bob (MvPolynomial.aeval φY msg) test
      (ltC.pullback φX φY) (eqC.pullback φX φY) (gtC.pullback φX φY)

@[simp]
theorem RealProtocolTree.cost_pullback {n r m : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) ℝ) (T : RealProtocolTree r m) :
    (T.pullback φX φY).cost = T.cost := by
  induction T with
  | leaf _ => rfl
  | node sp _ _ ltC eqC gtC ih1 ih2 ih3 =>
    cases sp <;> simp [pullback, ih1, ih2, ih3]

@[simp]
theorem RealProtocolTree.evalFrom_pullback {n r m : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) ℝ) (T : RealProtocolTree r m)
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (T.pullback φX φY).evalFrom tr u = T.evalFrom tr (evalPolyPair φX φY u) := by
  induction T with
  | leaf _ => rfl
  | node sp msg test ltC eqC gtC ih1 ih2 ih3 =>
    cases sp <;>
      simp only [pullback, RealProtocolTree.evalFrom_node, eval_evalPolyPair_fst,
        eval_evalPolyPair_snd, ih1, ih2, ih3]

/-- Pullback of a `ZeroTestProtocolTree` along local polynomial maps $(\varphi_X, \varphi_Y)$. -/
@[expose] noncomputable def ZeroTestProtocolTree.pullback {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) :
    ∀ {m : ℕ}, ZeroTestProtocolTree F r m → ZeroTestProtocolTree F n m
  | _, .leaf acc => .leaf acc
  | _, .node .alice msg test zC nzC =>
    .node .alice (MvPolynomial.aeval φX msg) test
      (zC.pullback φX φY) (nzC.pullback φX φY)
  | _, .node .bob msg test zC nzC =>
    .node .bob (MvPolynomial.aeval φY msg) test
      (zC.pullback φX φY) (nzC.pullback φX φY)

@[simp]
theorem ZeroTestProtocolTree.cost_pullback {F : Type*} [CommSemiring F] {n r m : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) (T : ZeroTestProtocolTree F r m) :
    (T.pullback φX φY).cost = T.cost := by
  induction T with
  | leaf _ => rfl
  | node sp _ _ zC nzC ih1 ih2 =>
    cases sp <;> simp [pullback, ih1, ih2]

@[simp]
theorem ZeroTestProtocolTree.evalFrom_pullback {F : Type*} [CommSemiring F] {n r m : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F) (T : ZeroTestProtocolTree F r m)
    (tr : Fin m → F) (u : (Fin n → F) × (Fin n → F)) :
    (T.pullback φX φY).evalFrom tr u = T.evalFrom tr (evalPolyPair φX φY u) := by
  induction T with
  | leaf _ => rfl
  | node sp msg test zC nzC ih1 ih2 =>
    cases sp
    · simp only [pullback, ZeroTestProtocolTree.evalFrom_node]
      rw [eval_evalPolyPair_fst]
      simp only [ih1, ih2]
    · simp only [pullback, ZeroTestProtocolTree.evalFrom_node]
      rw [eval_evalPolyPair_snd]
      simp only [ih1, ih2]

/-- Local polynomial reduction monotonicity for `dccReal`. -/
theorem dccReal_preimage_le {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) ℝ)
    (T : Set ((Fin r → ℝ) × (Fin r → ℝ))) :
    dccReal (evalPolyPair φX φY ⁻¹' T) ≤ dccReal T := by
  refine le_iInf₂ fun C hC ↦ ?_
  rw [← RealProtocolTree.cost_pullback φX φY C]
  refine dccReal_le_of_recognizes (C.pullback φX φY) fun u ↦ ?_
  rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0, RealProtocolTree.evalFrom_pullback,
    ← RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  exact hC (evalPolyPair φX φY u)

/-- Local polynomial reduction monotonicity for `pccReal`. -/
theorem pccReal_preimage_le {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) ℝ)
    (T : Set ((Fin r → ℝ) × (Fin r → ℝ))) :
    pccReal (evalPolyPair φX φY ⁻¹' T) ≤ pccReal T := by
  refine le_iInf₂ fun P hP ↦ ?_
  let Q : RealProbProtocol n :=
    { numProtocols := P.numProtocols
      protocols := fun i ↦ (P.protocols i).pullback φX φY
      weights := P.weights
      weights_pos := P.weights_pos
      sum_weights := P.sum_weights }
  have hcost : Q.cost ≤ P.cost := by
    rw [RealProbProtocol.cost_le_iff]
    intro i
    simp only [Q, RealProtocolTree.cost_pullback]
    exact (RealProbProtocol.cost_le_iff P P.cost).mp le_rfl i
  refine (pccReal_le_of_recognizes Q fun u ↦ ?_).trans (by exact_mod_cast hcost)
  have heq (i : Fin P.numProtocols) :
      RealDetProtocol.eval ((P.protocols i).pullback φX φY) u =
        (P.protocols i).eval (evalPolyPair φX φY u) := by
    rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0, RealProtocolTree.evalFrom_pullback,
      ← RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  refine (hP (evalPolyPair φX φY u)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [Q]
  by_cases h : (P.protocols i).eval (evalPolyPair φX φY u) = true ↔ evalPolyPair φX φY u ∈ T <;>
    simp [h, heq i]

/-- Local polynomial reduction monotonicity for `dccField`. -/
theorem dccField_preimage_le {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F)
    (T : Set ((Fin r → F) × (Fin r → F))) :
    dccField (evalPolyPair φX φY ⁻¹' T) ≤ dccField T := by
  refine le_iInf₂ fun C hC ↦ ?_
  rw [← ZeroTestProtocolTree.cost_pullback φX φY C]
  refine dccField_le_of_recognizes (C.pullback φX φY) fun u ↦ ?_
  rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0,
    ZeroTestProtocolTree.evalFrom_pullback,
      ← ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  exact hC (evalPolyPair φX φY u)

/-- Local polynomial reduction monotonicity for `pccField`. -/
theorem pccField_preimage_le {F : Type*} [CommSemiring F] {n r : ℕ}
    (φX φY : Fin r → MvPolynomial (Fin n) F)
    (T : Set ((Fin r → F) × (Fin r → F))) :
    pccField (evalPolyPair φX φY ⁻¹' T) ≤ pccField T := by
  refine le_iInf₂ fun P hP ↦ ?_
  let Q : ZeroTestProbProtocol F n :=
    { numProtocols := P.numProtocols
      protocols := fun i ↦ (P.protocols i).pullback φX φY
      weights := P.weights
      weights_pos := P.weights_pos
      sum_weights := P.sum_weights }
  have hcost : Q.cost ≤ P.cost := by
    rw [ZeroTestProbProtocol.cost_le_iff]
    intro i
    simp only [Q, ZeroTestProtocolTree.cost_pullback]
    exact (ZeroTestProbProtocol.cost_le_iff P P.cost).mp le_rfl i
  refine (pccField_le_of_recognizes Q fun u ↦ ?_).trans (by exact_mod_cast hcost)
  have heq (i : Fin P.numProtocols) :
      ZeroTestDetProtocol.eval ((P.protocols i).pullback φX φY) u =
        (P.protocols i).eval (evalPolyPair φX φY u) := by
    rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0,
      ZeroTestProtocolTree.evalFrom_pullback,
      ← ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
  refine (hP (evalPolyPair φX φY u)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [Q]
  by_cases h : (P.protocols i).eval (evalPolyPair φX φY u) = true ↔ evalPolyPair φX φY u ∈ T <;>
    simp [h, heq i]

/-! ### Trivial $2n$ Coordinate-Broadcasting Protocols (§2.2, §3) -/

private theorem cost_eqRec_real {n m₁ m₂ : ℕ} (h : m₁ = m₂) (T : RealProtocolTree n m₁) :
    (h ▸ T).cost = T.cost := by
  subst h; rfl

private theorem evalFrom_eqRec_real {n m₁ m₂ : ℕ} (h : m₁ = m₂) (T : RealProtocolTree n m₁)
    (tr : Fin m₂ → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (h ▸ T).evalFrom tr u = T.evalFrom (tr ∘ Fin.cast h) u := by
  subst h; rfl

/-- Helper tree where Alice broadcasts her last `k` coordinates (starting at index `n - k`) and
then runs `cont`. -/
private noncomputable def aliceBroadcastReal {n : ℕ} :
    ∀ (k m : ℕ), (hk : k ≤ n) → RealProtocolTree n (m + k) → RealProtocolTree n m
  | 0, _, _, cont => cont
  | k + 1, m, hk, cont =>
    have hidx : n - (k + 1) < n := by omega
    let sub := aliceBroadcastReal k (m + 1) (by omega) (Nat.add_right_comm m k 1 ▸ cont)
    .node .alice (MvPolynomial.X ⟨n - (k + 1), hidx⟩) 0 sub sub sub

private theorem cost_aliceBroadcastReal {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : RealProtocolTree n (m + k)),
      (aliceBroadcastReal k m hk cont).cost = k + cont.cost
  | 0, _, _, cont => by simp [aliceBroadcastReal]
  | k + 1, m, hk, cont => by
    simp only [aliceBroadcastReal, RealProtocolTree.cost_node, max_self,
      cost_aliceBroadcastReal k (m + 1) (Nat.le_of_succ_le hk) _,
      cost_eqRec_real (Nat.add_right_comm m k 1) cont]
    omega

private theorem evalFrom_aliceBroadcastReal {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : RealProtocolTree n (m + k))
      (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)),
      (aliceBroadcastReal k m hk cont).evalFrom tr u =
        cont.evalFrom
          (fun idx : Fin (m + k) ↦
            if h : idx.1 < m then tr ⟨idx.1, h⟩
            else u.1 ⟨n - k + (idx.1 - m), by omega⟩) u
  | 0, m, _, cont, tr, u => by
    simp only [aliceBroadcastReal]
    congr 1; ext ⟨i, hi⟩; simp [hi]
  | k + 1, m, hk, cont, tr, u => by
    simp only [aliceBroadcastReal, RealProtocolTree.evalFrom_node, map_zero, lt_self_iff_false,
      ↓reduceIte]
    rw [evalFrom_aliceBroadcastReal k (m + 1) (Nat.le_of_succ_le hk),
      evalFrom_eqRec_real (Nat.add_right_comm m k 1) cont]
    congr 1
    ext ⟨i, hi⟩
    simp only [Function.comp_apply, Fin.cast_mk]
    by_cases him : i < m
    · have him1 : i < m + 1 := by omega
      simp [him, him1, Fin.snoc]
    · by_cases hi_eq : i = m
      · subst hi_eq
        simp [Fin.snoc]
      · have hnot1 : ¬ i < m + 1 := by omega
        simp only [him, hnot1, ↓reduceDIte]
        exact congrArg u.1 (Fin.ext (by dsimp; omega))

/-- Helper tree where Bob broadcasts his last `k` coordinates (starting at index `n - k`) and
then runs `cont`. -/
private noncomputable def bobBroadcastReal {n : ℕ} :
    ∀ (k m : ℕ), (hk : k ≤ n) → RealProtocolTree n (m + k) → RealProtocolTree n m
  | 0, _, _, cont => cont
  | k + 1, m, hk, cont =>
    have hidx : n - (k + 1) < n := by omega
    let sub := bobBroadcastReal k (m + 1) (by omega) (Nat.add_right_comm m k 1 ▸ cont)
    .node .bob (MvPolynomial.X ⟨n - (k + 1), hidx⟩) 0 sub sub sub

private theorem cost_bobBroadcastReal {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : RealProtocolTree n (m + k)),
      (bobBroadcastReal k m hk cont).cost = k + cont.cost
  | 0, _, _, cont => by simp [bobBroadcastReal]
  | k + 1, m, hk, cont => by
    simp only [bobBroadcastReal, RealProtocolTree.cost_node, max_self,
      cost_bobBroadcastReal k (m + 1) (Nat.le_of_succ_le hk) _,
      cost_eqRec_real (Nat.add_right_comm m k 1) cont]
    omega

private theorem evalFrom_bobBroadcastReal {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : RealProtocolTree n (m + k))
      (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)),
      (bobBroadcastReal k m hk cont).evalFrom tr u =
        cont.evalFrom
          (fun idx : Fin (m + k) ↦
            if h : idx.1 < m then tr ⟨idx.1, h⟩
            else u.2 ⟨n - k + (idx.1 - m), by omega⟩) u
  | 0, m, _, cont, tr, u => by
    simp only [bobBroadcastReal]
    congr 1; ext ⟨i, hi⟩; simp [hi]
  | k + 1, m, hk, cont, tr, u => by
    simp only [bobBroadcastReal, RealProtocolTree.evalFrom_node, map_zero, lt_self_iff_false,
      ↓reduceIte]
    rw [evalFrom_bobBroadcastReal k (m + 1) (Nat.le_of_succ_le hk),
      evalFrom_eqRec_real (Nat.add_right_comm m k 1) cont]
    congr 1
    ext ⟨i, hi⟩
    simp only [Function.comp_apply, Fin.cast_mk]
    by_cases him : i < m
    · have him1 : i < m + 1 := by omega
      simp [him, him1, Fin.snoc]
    · by_cases hi_eq : i = m
      · subst hi_eq
        simp [Fin.snoc]
      · have hnot1 : ¬ i < m + 1 := by omega
        simp only [him, hnot1, ↓reduceDIte]
        exact congrArg u.2 (Fin.ext (by dsimp; omega))

private theorem eval_rename_broadcastMapVar {F : Type*} [CommSemiring F] {d : ℕ}
    (p : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) F)
    (u : (Fin (d + 1) → F) × (Fin (d + 1) → F)) :
    let mapVar : Fin (d + 1) ⊕ Fin (d + 1) → Fin (0 + (d + 1) + d + 1) :=
      Sum.elim (fun i ↦ ⟨i.1, by omega⟩)
        (fun j ↦ if j.1 = 0 then Fin.last (0 + (d + 1) + d) else ⟨(d + 1) + (j.1 - 1), by omega⟩)
    let tr0 : Fin (0 + (d + 1) + d) → F := fun idx ↦
      if h : idx.1 < 0 + (d + 1) then
        if h0 : idx.1 < 0 then Fin.elim0 ⟨idx.1, h0⟩
        else u.1 ⟨d + 1 - (d + 1) + (idx.1 - 0), by omega⟩
      else u.2 ⟨d + 1 - d + (idx.1 - (0 + (d + 1))), by omega⟩
    MvPolynomial.eval
        (Fin.snoc tr0 (MvPolynomial.eval u.2 (MvPolynomial.X (0 : Fin (d + 1)))))
        (MvPolynomial.rename mapVar p) =
      evalXY p u := by
  intro mapVar tr0
  rw [MvPolynomial.eval_rename, ← eval_xyEquivSum]
  suffices Fin.snoc tr0 (MvPolynomial.eval u.2 (MvPolynomial.X (0 : Fin (d + 1)))) ∘ mapVar =
      xyEquivSum F (d + 1) u by
    rw [this]
  ext w
  rcases w with i | j
  · have h1 : i.1 < d + 1 + d := by omega
    have h2 : i.1 ≤ d := by omega
    simp [mapVar, tr0, Fin.snoc, h1, h2]
  · by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0
      subst hj_eq
      simp [mapVar, tr0]
    · have h1 : d + 1 + (j.1 - 1) < 0 + (d + 1) + d := by have := j.isLt; omega
      have h2 : ¬ d + 1 + (j.1 - 1) < 0 + (d + 1) := by omega
      simp only [Function.comp_apply, mapVar, tr0, Sum.elim_inr, hj0, ↓reduceIte, Fin.snoc, h1,
        ↓reduceDIte, Fin.castLT_mk, h2, xyEquivSum_inr]
      exact congrArg u.2 (Fin.ext (by dsimp; omega))

private theorem dccReal_fin0_le_zero (S : Set ((Fin 0 → ℝ) × (Fin 0 → ℝ))) :
    dccReal S ≤ 0 := by
  classical
  by_cases h0 : (Fin.elim0, Fin.elim0) ∈ S
  · refine (dccReal_le_of_recognizes (.leaf true) fun u ↦ ?_).trans (by simp)
    have hu : u = (Fin.elim0, Fin.elim0) := by ext i <;> exact Fin.elim0 i
    rw [hu]; simp [h0]
  · refine (dccReal_le_of_recognizes (.leaf false) fun u ↦ ?_).trans (by simp)
    have hu : u = (Fin.elim0, Fin.elim0) := by ext i <;> exact Fin.elim0 i
    rw [hu]; simp [h0]

/-- Real coordinate-broadcasting protocol for `thresholdSetXY p` ($p(X, Y) \le 0$) of cost $2n$. -/
theorem dccReal_thresholdSetXY_le {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    dccReal (thresholdSetXY p) ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using dccReal_fin0_le_zero (thresholdSetXY p)
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := Nat.exists_eq_add_of_le' hn_pos
    let mapVar : Fin (d + 1) ⊕ Fin (d + 1) → Fin (0 + (d + 1) + d + 1) :=
      Sum.elim (fun i ↦ ⟨i.1, by omega⟩)
        (fun j ↦ if j.1 = 0 then Fin.last (0 + (d + 1) + d) else ⟨(d + 1) + (j.1 - 1), by omega⟩)
    let pTest : MvPolynomial (Fin (0 + (d + 1) + d + 1)) ℝ := MvPolynomial.rename mapVar p
    let lastNode : RealProtocolTree (d + 1) (0 + (d + 1) + d) :=
      .node .bob (MvPolynomial.X 0) pTest (.leaf true) (.leaf true) (.leaf false)
    let C : RealDetProtocol (d + 1) :=
      aliceBroadcastReal (d + 1) 0 le_rfl (bobBroadcastReal d (0 + (d + 1)) (by omega) lastNode)
    have hcost : C.cost = 2 * (d + 1) := by
      simp only [C, cost_aliceBroadcastReal, cost_bobBroadcastReal, lastNode,
        RealProtocolTree.cost_node, RealProtocolTree.cost_leaf]
      omega
    refine (dccReal_le_of_recognizes C fun u ↦ ?_).trans (by simp [hcost])
    rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
    simp only [C, evalFrom_aliceBroadcastReal, evalFrom_bobBroadcastReal,
      lastNode, RealProtocolTree.evalFrom_node, RealProtocolTree.evalFrom_leaf]
    rw [eval_rename_broadcastMapVar p u]
    rcases lt_trichotomy (evalXY p u) 0 with hlt | heq | hgt
    · simp [hlt, hlt.le]
    · simp [heq]
    · simp [not_lt.mpr hgt.le, ne_of_gt hgt, not_le.mpr hgt]

/-- Real coordinate-broadcasting protocol for `strictThresholdSetXY p` ($p(X, Y) < 0$) of cost
$2n$. -/
theorem dccReal_strictThresholdSetXY_le {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    dccReal (strictThresholdSetXY p) ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using dccReal_fin0_le_zero (strictThresholdSetXY p)
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := Nat.exists_eq_add_of_le' hn_pos
    let mapVar : Fin (d + 1) ⊕ Fin (d + 1) → Fin (0 + (d + 1) + d + 1) :=
      Sum.elim (fun i ↦ ⟨i.1, by omega⟩)
        (fun j ↦ if j.1 = 0 then Fin.last (0 + (d + 1) + d) else ⟨(d + 1) + (j.1 - 1), by omega⟩)
    let pTest : MvPolynomial (Fin (0 + (d + 1) + d + 1)) ℝ := MvPolynomial.rename mapVar p
    let lastNode : RealProtocolTree (d + 1) (0 + (d + 1) + d) :=
      .node .bob (MvPolynomial.X 0) pTest (.leaf true) (.leaf false) (.leaf false)
    let C : RealDetProtocol (d + 1) :=
      aliceBroadcastReal (d + 1) 0 le_rfl (bobBroadcastReal d (0 + (d + 1)) (by omega) lastNode)
    have hcost : C.cost = 2 * (d + 1) := by
      simp only [C, cost_aliceBroadcastReal, cost_bobBroadcastReal, lastNode,
        RealProtocolTree.cost_node, RealProtocolTree.cost_leaf]
      omega
    refine (dccReal_le_of_recognizes C fun u ↦ ?_).trans (by simp [hcost])
    rw [RealDetProtocol.eval_eq_evalFrom_of_eq _ Fin.elim0]
    simp only [C, evalFrom_aliceBroadcastReal, evalFrom_bobBroadcastReal,
      lastNode, RealProtocolTree.evalFrom_node, RealProtocolTree.evalFrom_leaf]
    rw [eval_rename_broadcastMapVar p u]
    rcases lt_trichotomy (evalXY p u) 0 with hlt | heq | hgt
    · simp [hlt]
    · simp [heq]
    · simp [not_lt.mpr hgt.le, ne_of_gt hgt]

theorem ZeroTestProtocolTree.cost_eqRec {F : Type*} [CommSemiring F] {n m₁ m₂ : ℕ}
    (h : m₁ = m₂) (T : ZeroTestProtocolTree F n m₁) :
    (h ▸ T).cost = T.cost := by
  subst h; rfl

theorem ZeroTestProtocolTree.evalFrom_eqRec {F : Type*} [CommSemiring F] {n m₁ m₂ : ℕ}
    (h : m₁ = m₂) (T : ZeroTestProtocolTree F n m₁)
    (tr : Fin m₂ → F) (u : (Fin n → F) × (Fin n → F)) :
    (h ▸ T).evalFrom tr u = T.evalFrom (tr ∘ Fin.cast h) u := by
  subst h; rfl

/-- Zero-test coordinate-broadcasting helpers over an arbitrary `CommSemiring F`. -/
private noncomputable def aliceBroadcastField {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ (k m : ℕ), (hk : k ≤ n) → ZeroTestProtocolTree F n (m + k) → ZeroTestProtocolTree F n m
  | 0, _, _, cont => cont
  | k + 1, m, hk, cont =>
    have hidx : n - (k + 1) < n := by omega
    let sub := aliceBroadcastField k (m + 1) (by omega) (Nat.add_right_comm m k 1 ▸ cont)
    .node .alice (MvPolynomial.X ⟨n - (k + 1), hidx⟩) 0 sub sub

private theorem cost_aliceBroadcastField {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : ZeroTestProtocolTree F n (m + k)),
      (aliceBroadcastField k m hk cont).cost = k + cont.cost
  | 0, _, _, cont => by simp [aliceBroadcastField]
  | k + 1, m, hk, cont => by
    simp only [aliceBroadcastField, ZeroTestProtocolTree.cost_node, max_self,
      cost_aliceBroadcastField k (m + 1) (Nat.le_of_succ_le hk) _,
      ZeroTestProtocolTree.cost_eqRec (Nat.add_right_comm m k 1) cont]
    omega

private theorem evalFrom_aliceBroadcastField {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : ZeroTestProtocolTree F n (m + k))
      (tr : Fin m → F) (u : (Fin n → F) × (Fin n → F)),
      (aliceBroadcastField k m hk cont).evalFrom tr u =
        cont.evalFrom
          (fun idx : Fin (m + k) ↦
            if h : idx.1 < m then tr ⟨idx.1, h⟩
            else u.1 ⟨n - k + (idx.1 - m), by omega⟩) u
  | 0, m, _, cont, tr, u => by
    simp only [aliceBroadcastField]
    congr 1; ext ⟨i, hi⟩; simp [hi]
  | k + 1, m, hk, cont, tr, u => by
    simp only [aliceBroadcastField, ZeroTestProtocolTree.evalFrom_node, map_zero, ↓reduceIte]
    rw [evalFrom_aliceBroadcastField k (m + 1) (Nat.le_of_succ_le hk),
      ZeroTestProtocolTree.evalFrom_eqRec (Nat.add_right_comm m k 1) cont]
    congr 1; ext ⟨i, hi⟩
    simp only [Function.comp_apply, Fin.cast_mk]
    by_cases him : i < m
    · have him1 : i < m + 1 := by omega
      simp [him, him1, Fin.snoc]
    · by_cases hi_eq : i = m
      · subst hi_eq; simp [Fin.snoc]
      · have hnot1 : ¬ i < m + 1 := by omega
        simp only [him, hnot1, ↓reduceDIte]
        exact congrArg u.1 (Fin.ext (by dsimp; omega))

private noncomputable def bobBroadcastField {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ (k m : ℕ), (hk : k ≤ n) → ZeroTestProtocolTree F n (m + k) → ZeroTestProtocolTree F n m
  | 0, _, _, cont => cont
  | k + 1, m, hk, cont =>
    have hidx : n - (k + 1) < n := by omega
    let sub := bobBroadcastField k (m + 1) (by omega) (Nat.add_right_comm m k 1 ▸ cont)
    .node .bob (MvPolynomial.X ⟨n - (k + 1), hidx⟩) 0 sub sub

private theorem cost_bobBroadcastField {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : ZeroTestProtocolTree F n (m + k)),
      (bobBroadcastField k m hk cont).cost = k + cont.cost
  | 0, _, _, cont => by simp [bobBroadcastField]
  | k + 1, m, hk, cont => by
    simp only [bobBroadcastField, ZeroTestProtocolTree.cost_node, max_self,
      cost_bobBroadcastField k (m + 1) (Nat.le_of_succ_le hk) _,
      ZeroTestProtocolTree.cost_eqRec (Nat.add_right_comm m k 1) cont]
    omega

private theorem evalFrom_bobBroadcastField {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (cont : ZeroTestProtocolTree F n (m + k))
      (tr : Fin m → F) (u : (Fin n → F) × (Fin n → F)),
      (bobBroadcastField k m hk cont).evalFrom tr u =
        cont.evalFrom
          (fun idx : Fin (m + k) ↦
            if h : idx.1 < m then tr ⟨idx.1, h⟩
            else u.2 ⟨n - k + (idx.1 - m), by omega⟩) u
  | 0, m, _, cont, tr, u => by
    simp only [bobBroadcastField]
    congr 1; ext ⟨i, hi⟩; simp [hi]
  | k + 1, m, hk, cont, tr, u => by
    simp only [bobBroadcastField, ZeroTestProtocolTree.evalFrom_node, map_zero, ↓reduceIte]
    rw [evalFrom_bobBroadcastField k (m + 1) (Nat.le_of_succ_le hk),
      ZeroTestProtocolTree.evalFrom_eqRec (Nat.add_right_comm m k 1) cont]
    congr 1; ext ⟨i, hi⟩
    simp only [Function.comp_apply, Fin.cast_mk]
    by_cases him : i < m
    · have him1 : i < m + 1 := by omega
      simp [him, him1, Fin.snoc]
    · by_cases hi_eq : i = m
      · subst hi_eq; simp [Fin.snoc]
      · have hnot1 : ¬ i < m + 1 := by omega
        simp only [him, hnot1, ↓reduceDIte]
        exact congrArg u.2 (Fin.ext (by dsimp; omega))

private theorem dccField_fin0_le_zero {F : Type*} [CommSemiring F]
    (S : Set ((Fin 0 → F) × (Fin 0 → F))) :
    dccField S ≤ 0 := by
  classical
  by_cases h0 : (Fin.elim0, Fin.elim0) ∈ S
  · refine (dccField_le_of_recognizes (.leaf true) fun u ↦ ?_).trans (by simp)
    have hu : u = (Fin.elim0, Fin.elim0) := by ext i <;> exact Fin.elim0 i
    rw [hu]; simp [h0]
  · refine (dccField_le_of_recognizes (.leaf false) fun u ↦ ?_).trans (by simp)
    have hu : u = (Fin.elim0, Fin.elim0) := by ext i <;> exact Fin.elim0 i
    rw [hu]; simp [h0]

/-- Coordinate-broadcasting protocol for `zeroSetXY p` over `F` of cost at most $2n$. -/
theorem dccField_zeroSetXY_le {F : Type*} [CommSemiring F] {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) F) :
    dccField (zeroSetXY p) ≤ 2 * n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using dccField_fin0_le_zero (zeroSetXY p)
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := Nat.exists_eq_add_of_le' hn_pos
    let mapVar : Fin (d + 1) ⊕ Fin (d + 1) → Fin (0 + (d + 1) + d + 1) :=
      Sum.elim (fun i ↦ ⟨i.1, by omega⟩)
        (fun j ↦ if j.1 = 0 then Fin.last (0 + (d + 1) + d) else ⟨(d + 1) + (j.1 - 1), by omega⟩)
    let pTest : MvPolynomial (Fin (0 + (d + 1) + d + 1)) F := MvPolynomial.rename mapVar p
    let lastNode : ZeroTestProtocolTree F (d + 1) (0 + (d + 1) + d) :=
      .node .bob (MvPolynomial.X 0) pTest (.leaf true) (.leaf false)
    let C : ZeroTestDetProtocol F (d + 1) :=
      aliceBroadcastField (d + 1) 0 le_rfl (bobBroadcastField d (0 + (d + 1)) (by omega) lastNode)
    have hcost : C.cost = 2 * (d + 1) := by
      simp only [C, cost_aliceBroadcastField, cost_bobBroadcastField, lastNode,
        ZeroTestProtocolTree.cost_node, ZeroTestProtocolTree.cost_leaf]
      omega
    refine (dccField_le_of_recognizes C fun u ↦ ?_).trans (by simp [hcost])
    rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ (Fin.elim0 : Fin 0 → F)]
    simp only [C, evalFrom_aliceBroadcastField,
      evalFrom_bobBroadcastField, lastNode, ZeroTestProtocolTree.evalFrom_node,
      ZeroTestProtocolTree.evalFrom_leaf]
    rw [eval_rename_broadcastMapVar p u]
    by_cases h0 : evalXY p u = 0 <;> simp [h0]

/-- Real coordinate-broadcasting protocol for `zeroSetXY p` of cost at most $2n$. -/
theorem dccReal_zeroSetXY_le {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    dccReal (zeroSetXY p) ≤ 2 * n :=
  (dccReal_le_dccField (zeroSetXY p)).trans (dccField_zeroSetXY_le p)

/-- Sequential coordinate comparison subtree for `exactEqualitySet F n` after Alice has broadcast
all `n` coordinates. -/
private noncomputable def bobCompareEqField {F : Type*} [CommRing F] {n : ℕ} :
    ∀ (k m : ℕ), (hk : k ≤ n) → (hm : n ≤ m) → ZeroTestProtocolTree F n m
  | 0, _, _, _ => .leaf true
  | k + 1, m, hk, hm =>
    have hidx : n - (k + 1) < n := by omega
    let testDiff : MvPolynomial (Fin (m + 1)) F :=
      MvPolynomial.X ⟨n - (k + 1), by omega⟩ - MvPolynomial.X (Fin.last m)
    .node .bob (MvPolynomial.X ⟨n - (k + 1), hidx⟩) testDiff
      (bobCompareEqField k (m + 1) (by omega) (by omega))
      (.leaf false)

private theorem cost_bobCompareEqField {F : Type*} [CommRing F] {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (hm : n ≤ m),
      (bobCompareEqField (F := F) k m hk hm).cost ≤ k
  | 0, _, _, _ => by simp [bobCompareEqField]
  | k + 1, m, hk, hm => by
    simp only [bobCompareEqField, ZeroTestProtocolTree.cost_node, ZeroTestProtocolTree.cost_leaf]
    have ih := cost_bobCompareEqField (F := F) (n := n) k (m + 1) (by omega) (by omega)
    omega

private theorem evalFrom_bobCompareEqField {F : Type*} [CommRing F] {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ n) (hm : n ≤ m) (tr : Fin m → F) (u : (Fin n → F) × (Fin n → F)),
      (∀ i : Fin n, tr ⟨i.1, by omega⟩ = u.1 i) →
      ((bobCompareEqField k m hk hm).evalFrom tr u = true ↔
        ∀ j : Fin n, n - k ≤ j.1 → u.1 j = u.2 j)
  | 0, _, _, _, _, _, _ => by
    simp only [bobCompareEqField, ZeroTestProtocolTree.evalFrom_leaf, Nat.sub_zero, true_iff]
    intro j hj
    have := j.isLt
    omega
  | k + 1, m, hk, hm, tr, u, htr => by
    classical
    simp only [bobCompareEqField, ZeroTestProtocolTree.evalFrom_node,
      ZeroTestProtocolTree.evalFrom_leaf]
    let idx0 : Fin n := ⟨n - (k + 1), by omega⟩
    have htest :
        MvPolynomial.eval (Fin.snoc tr (MvPolynomial.eval u.2 (MvPolynomial.X idx0)))
          (MvPolynomial.X ⟨n - (k + 1), by omega⟩ - MvPolynomial.X (Fin.last m)) =
          u.1 idx0 - u.2 idx0 := by
      have h1 : n - (k + 1) < m := by omega
      simp only [map_sub, MvPolynomial.eval_X, Fin.snoc_last]
      rw [Fin.snoc]
      simp only [h1, ↓reduceDIte, Fin.castLT_mk, sub_left_inj]
      exact htr idx0
    rw [htest, sub_eq_zero]
    by_cases heq : u.1 idx0 = u.2 idx0
    · simp only [heq, ↓reduceIte]
      have htr' : ∀ i : Fin n,
          Fin.snoc (α := fun _ ↦ F) tr (u.2 idx0) (⟨i.1, by have := i.isLt; omega⟩ : Fin (m + 1)) =
            u.1 i := by
        intro i
        have := i.isLt
        have hi : i.1 < m := by omega
        rw [Fin.snoc]
        simp only [hi, ↓reduceDIte, Fin.castLT_mk]
        exact htr i
      simp only [MvPolynomial.eval_X]
      rw [evalFrom_bobCompareEqField k (m + 1) (by omega) (by omega) _ u htr']
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ h j (by omega)⟩
      by_cases hj0 : j.1 = n - (k + 1)
      · have hj_eq : j = idx0 := Fin.ext hj0
        rw [hj_eq]; exact heq
      · exact h j (by omega)
    · simp only [heq, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨idx0, le_rfl, heq⟩

/-- Coordinate-broadcasting deterministic upper bound $\mathrm{DCC}_F(V(X - Y)) \le 2n$ over any
commutative ring (`main.tex:766`). -/
theorem dccField_exactEqualitySet_le {F : Type*} [CommRing F] (n : ℕ) :
    dccField (exactEqualitySet F n) ≤ 2 * n := by
  let C : ZeroTestDetProtocol F n :=
    aliceBroadcastField n 0 le_rfl (bobCompareEqField n (0 + n) le_rfl (by omega))
  have hcost : C.cost ≤ 2 * n := by
    have h1 := cost_bobCompareEqField (F := F) n (0 + n) le_rfl (by omega)
    simp only [C, cost_aliceBroadcastField]
    omega
  refine (dccField_le_of_recognizes C fun u ↦ ?_).trans (by exact_mod_cast hcost)
  rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ (Fin.elim0 : Fin 0 → F)]
  simp only [C, evalFrom_aliceBroadcastField]
  rw [evalFrom_bobCompareEqField n (0 + n) le_rfl (by omega)]
  · simp [funext_iff]
  · intro i
    have hnot : ¬ i.1 < 0 := by omega
    simp [hnot]

/-- Coordinate-broadcasting deterministic upper bound $\mathrm{DCC}_{\mathbb{R}}(V(X - Y)) \le 2n$
(`main.tex:494, 766`). -/
theorem dccReal_exactEqualitySet_le (n : ℕ) :
    dccReal (exactEqualitySet ℝ n) ≤ 2 * n :=
  (dccReal_le_dccField (exactEqualitySet ℝ n)).trans (dccField_exactEqualitySet_le n)

/-! ### Uniform Finite-Grid Probabilistic Protocols & Example 2.10 (`main.tex:528-552`) -/

/-- Helper building a uniform `ZeroTestProbProtocol F n` over a nonempty finite index set `I` of
deterministic protocols of cost at most `c`. -/
noncomputable def uniformZeroTestProbProtocol {F ι : Type*} [CommSemiring F] {n : ℕ}
    (I : Finset ι) (hI : I.Nonempty) (T : ι → ZeroTestDetProtocol F n) :
    ZeroTestProbProtocol F n :=
  let e : Fin I.card ≃ I := (Fintype.equivOfCardEq (by simp)).symm
  { numProtocols := I.card
    protocols := fun j ↦ T (e j).1
    weights := fun _ ↦ (I.card : ℝ)⁻¹
    weights_pos := fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr hI.card_pos)
    sum_weights := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hI.card_pos.ne') }

theorem pccField_le_of_uniform {F ι : Type*} [CommSemiring F] {n c : ℕ}
    {S : Set ((Fin n → F) × (Fin n → F))}
    (I : Finset ι) (hI : I.Nonempty) (T : ι → ZeroTestDetProtocol F n)
    (hcost : ∀ a ∈ I, (T a).cost ≤ c)
    (herr : ∀ u : (Fin n → F) × (Fin n → F),
      (2 : ℝ) / 3 * (I.card : ℝ) ≤
        ((@Finset.filter _ (fun a ↦ ((T a).eval u = true ↔ u ∈ S))
          (Classical.decPred _) I).card : ℝ)) :
    pccField S ≤ c := by
  classical
  let P := uniformZeroTestProbProtocol I hI T
  let e : Fin I.card ≃ I := (Fintype.equivOfCardEq (by simp)).symm
  have hP_cost : P.cost ≤ c := by
    rw [ZeroTestProbProtocol.cost_le_iff]
    intro j
    exact hcost _ (e j).2
  refine (pccField_le_of_recognizes P fun u ↦ ?_).trans (by exact_mod_cast hP_cost)
  have hsum' :
      (∑ j : Fin I.card,
        if ((T (e j).1).eval u = true ↔ u ∈ S) then (I.card : ℝ)⁻¹ else 0) =
      ((I.filter (fun a ↦ ((T a).eval u = true ↔ u ∈ S))).card : ℝ) / (I.card : ℝ) := by
    have hbij :
        (∑ j : Fin I.card,
          if ((T (e j).1).eval u = true ↔ u ∈ S) then (I.card : ℝ)⁻¹ else 0) =
        ∑ a ∈ I.attach,
          if ((T a.1).eval u = true ↔ u ∈ S) then (I.card : ℝ)⁻¹ else 0 :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [hbij, Finset.sum_attach I (fun a ↦ if ((T a).eval u = true ↔ u ∈ S) then (I.card : ℝ)⁻¹
      else 0), Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      div_eq_mul_inv]
  have hbound : (2 : ℝ) / 3 ≤ ∑ j : Fin I.card,
      if ((T (e j).1).eval u = true ↔ u ∈ S) then (I.card : ℝ)⁻¹ else 0 := by
    rw [hsum', le_div_iff₀ (Nat.cast_pos.mpr hI.card_pos)]
    have hfilt : I.filter (fun a ↦ ((T a).eval u = true ↔ u ∈ S)) =
        @Finset.filter _ (fun a ↦ ((T a).eval u = true ↔ u ∈ S)) (Classical.decPred _) I := by
      congr
    rw [hfilt]
    exact herr u
  refine hbound.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  change (if ((T (e j).1).eval u = true ↔ u ∈ S) then (I.card : ℝ)⁻¹ else 0) =
    @ite _ ((T (e j).1).eval u = true ↔ u ∈ S) (Classical.propDecidable _) (I.card : ℝ)⁻¹ 0
  split_ifs <;> rfl

/-- **Example 2.10 (`main.tex:528-552`)**: over any infinite field $F$, the exact-equality set
$V(X - Y)$ admits a bounded-error probabilistic communication protocol of cost at most $2$. -/
theorem pccField_exactEqualitySet_le_two {F : Type*} [Field F] [Infinite F] (n : ℕ) :
    pccField (exactEqualitySet F n) ≤ 2 := by
  classical
  let M : ℕ := 3 * n + 1
  let A : Finset F := (Finset.range M).map (Infinite.natEmbedding F)
  have hA_card : A.card = M := by simp [A, M]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let polyAt (α : F) : MvPolynomial (Fin n) F :=
    ∑ i : Fin n, MvPolynomial.C (α ^ i.1) * MvPolynomial.X i
  let T (α : F) : ZeroTestDetProtocol F n :=
    .node .alice (polyAt α) 0
      (.node .bob (polyAt α) (MvPolynomial.X 0 - MvPolynomial.X 1) (.leaf true) (.leaf false))
      (.leaf false)
  have hT_cost (α : F) : (T α).cost ≤ 2 := by
    simp [T]
  have hT_eval (α : F) (u : (Fin n → F) × (Fin n → F)) :
      ((T α).eval u = true) ↔
        (∑ i : Fin n, (u.1 i - u.2 i) * α ^ i.1 = 0) := by
    rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ (Fin.elim0 : Fin 0 → F)]
    simp only [T, ZeroTestProtocolTree.evalFrom_node, ZeroTestProtocolTree.evalFrom_leaf,
      map_zero, ↓reduceIte, map_sub, MvPolynomial.eval_X]
    have h0 :
        Fin.snoc (α := fun _ ↦ F)
          (Fin.snoc (α := fun _ ↦ F) (Fin.elim0 : Fin 0 → F) (MvPolynomial.eval u.1 (polyAt α)))
          (MvPolynomial.eval u.2 (polyAt α)) (0 : Fin 2) =
        MvPolynomial.eval u.1 (polyAt α) := by
      simp [Fin.snoc]
    have h1 :
        Fin.snoc (α := fun _ ↦ F)
          (Fin.snoc (α := fun _ ↦ F) (Fin.elim0 : Fin 0 → F) (MvPolynomial.eval u.1 (polyAt α)))
          (MvPolynomial.eval u.2 (polyAt α)) (1 : Fin 2) =
        MvPolynomial.eval u.2 (polyAt α) := by
      simp [Fin.snoc]
    rw [h0, h1]
    have hdiff :
        MvPolynomial.eval u.1 (polyAt α) - MvPolynomial.eval u.2 (polyAt α) =
          ∑ i : Fin n, (u.1 i - u.2 i) * α ^ i.1 := by
      simp only [polyAt, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdiff]
    by_cases hz : (∑ i : Fin n, (u.1 i - u.2 i) * α ^ i.1) = 0 <;> simp [hz]
  refine pccField_le_of_uniform A hA_ne T (fun α _ ↦ hT_cost α) fun u ↦ ?_
  have hfilt_eq :
      @Finset.filter _ (fun α ↦ ((T α).eval u = true ↔ u ∈ exactEqualitySet F n))
        (Classical.decPred _) A =
      A.filter (fun α ↦ ((T α).eval u = true ↔ u ∈ exactEqualitySet F n)) := by
    congr
  rw [hfilt_eq]
  by_cases hu : u ∈ exactEqualitySet F n
  · have hall : A.filter (fun α ↦ ((T α).eval u = true ↔ u ∈ exactEqualitySet F n)) = A := by
      rw [Finset.filter_eq_self]
      intro α _
      rw [iff_true_right hu, hT_eval, show u.1 = u.2 from hu]
      simp
    rw [hall, hA_card]
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  · -- When `u.1 ≠ u.2`, the nonzero polynomial `q(t) = ∑ (u.1 i - u.2 i) t^i` has degree `< n`,
    -- hence at most `n` roots in `A`.
    have hne_fn : u.1 ≠ u.2 := hu
    rw [Function.ne_iff] at hne_fn
    obtain ⟨i₀, hi₀⟩ := hne_fn
    let q : Polynomial F := ∑ i : Fin n, Polynomial.C (u.1 i - u.2 i) * Polynomial.X ^ i.1
    have hq_coeff (m : ℕ) : q.coeff m = if h : m < n then u.1 ⟨m, h⟩ - u.2 ⟨m, h⟩ else 0 := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm : m < n
      · simp only [hm, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hjm
          have hne_val : m ≠ j.1 := fun heq ↦ hjm (Fin.ext heq.symm)
          simp [hne_val]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hm, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne_val : m ≠ j.1 := by omega
        simp [hne_val]
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc := congrArg (fun P : Polynomial F ↦ P.coeff i₀.1) h0
      rw [hq_coeff, Polynomial.coeff_zero] at hc
      simp only [i₀.isLt, ↓reduceDIte, sub_eq_zero] at hc
      exact hi₀ hc
    have hq_deg : q.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hmn : ¬ m < n := by omega
      rw [hq_coeff]
      simp only [hmn, ↓reduceDIte]
    have hbad_le :
        (A.filter (fun α ↦ (T α).eval u = true)).card ≤ n := by
      have hsub : A.filter (fun α ↦ (T α).eval u = true) ⊆ q.roots.toFinset := by
        intro α hα
        rw [Finset.mem_filter] at hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
        rw [hT_eval] at hα
        rw [← Polynomial.coe_evalRingHom]
        simpa [q, map_sum, map_mul, map_pow] using hα.2
      calc (A.filter (fun α ↦ (T α).eval u = true)).card
          ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
        _ ≤ q.natDegree :=
            WithBot.coe_le_coe.mp ((Polynomial.card_roots hq_ne).trans
              Polynomial.degree_le_natDegree)
        _ ≤ n := hq_deg
    have hgood_eq :
        A.filter (fun α ↦ ((T α).eval u = true ↔ u ∈ exactEqualitySet F n)) =
          A \ A.filter (fun α ↦ (T α).eval u = true) := by
      ext α
      by_cases h : (T α).eval u = true <;> simp [hu, h]
    rw [hgood_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ A), hA_card]
    have hsub_nat : 2 * n + 1 ≤ M - (A.filter (fun α ↦ (T α).eval u = true)).card := by
      dsimp [M]; omega
    have hcast : ((2 * n + 1 : ℕ) : ℝ) ≤
        ((M - (A.filter (fun α ↦ (T α).eval u = true)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsub_nat
    push_cast at hcast
    dsimp [M] at hcast ⊢
    push_cast
    linarith

/-- **Example 2.10 over $\mathbb{R}$ (`main.tex:528-552`)**:
$\mathrm{PCC}_{\mathbb{R}}(V(X - Y)) \le 2$. -/
theorem pccReal_exactEqualitySet_le_two (n : ℕ) :
    pccReal (exactEqualitySet ℝ n) ≤ 2 :=
  (pccReal_le_pccField (exactEqualitySet ℝ n)).trans (pccField_exactEqualitySet_le_two n)

/-- **Example 2.10 over $\mathbb{C}$ (`main.tex:528-552`)**:
$\mathrm{PCC}_{\mathbb{C}}(V(X - Y)) \le 2$. -/
theorem pccComplex_exactEqualitySet_le_two (n : ℕ) :
    pccComplex (exactEqualitySet ℂ n) ≤ 2 :=
  pccField_exactEqualitySet_le_two n

/-! ### Observation 3.1: Exact Equality Under the Integer Promise (`main.tex:567-627`) -/

/-- Promise set $\mathbb{Z}^n \times \mathbb{Z}^n \subseteq F^n \times F^n$ of integer-valued input
vectors (Observation 3.1, `main.tex:569`). -/
@[expose] def intPromise (F : Type*) [Ring F] (n : ℕ) : Set ((Fin n → F) × (Fin n → F)) :=
  {u | (∀ i : Fin n, ∃ z : ℤ, u.1 i = z) ∧ (∀ j : Fin n, ∃ w : ℤ, u.2 j = w)}

private def phiInt (z : ℤ) : ℤ := 2 * z ^ 2 - z

private def psiInt (u v : ℤ) : ℤ := (u + v) ^ 2 + v

private theorem phiInt_nonneg (z : ℤ) : 0 ≤ phiInt z := by
  dsimp [phiInt]
  rcases le_or_gt z 0 with hz | hz
  · nlinarith
  · have hz1 : 1 ≤ z := by omega
    nlinarith

private theorem phiInt_injective : Function.Injective phiInt := by
  intro z w h
  dsimp [phiInt] at h
  have hfac : (z - w) * (2 * (z + w) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hzw | hodd
  · omega
  · omega

private theorem psiInt_nonneg {u v : ℤ} (hv : 0 ≤ v) : 0 ≤ psiInt u v := by
  dsimp [psiInt]; positivity

private theorem psiInt_injective {u v u' v' : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u') (hv' : 0 ≤ v')
    (h : psiInt u v = psiInt u' v') : u = u' ∧ v = v' := by
  dsimp [psiInt] at h
  have hs_eq : u + v = u' + v' := by
    rcases lt_trichotomy (u + v) (u' + v') with hlt | heq | hgt
    · have hle : u + v + 1 ≤ u' + v' := by omega
      nlinarith
    · exact heq
    · have hle : u' + v' + 1 ≤ u + v := by omega
      nlinarith
  have hv_eq : v = v' := by nlinarith
  exact ⟨by omega, hv_eq⟩

/-- Recursive integer Cantor encoding $\Phi_n : \mathbb{Z}^n \to \mathbb{Z}_{\ge 0}$
(`main.tex:598-604`). -/
def cantorIntVal : ∀ {n : ℕ}, (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | 1, z => phiInt (z 0)
  | n + 2, z => psiInt (cantorIntVal (Fin.init z)) (phiInt (z (Fin.last (n + 1))))

private theorem cantorIntVal_nonneg : ∀ {n : ℕ} (z : Fin n → ℤ), 0 ≤ cantorIntVal z
  | 0, _ => le_rfl
  | 1, z => phiInt_nonneg (z 0)
  | _ + 2, _ => psiInt_nonneg (phiInt_nonneg _)

private theorem cantorIntVal_injective : ∀ {n : ℕ}, Function.Injective (@cantorIntVal n)
  | 0 => fun x y _ ↦ funext fun i ↦ Fin.elim0 i
  | 1 => fun x y h ↦ funext fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact phiInt_injective h
  | n + 2 => fun x y h ↦ by
    obtain ⟨hinit, hlast⟩ := psiInt_injective
      (cantorIntVal_nonneg _) (phiInt_nonneg _)
      (cantorIntVal_nonneg _) (phiInt_nonneg _) h
    have h1 := cantorIntVal_injective hinit
    have h2 := phiInt_injective hlast
    ext k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · exact congrFun h1 j
    · exact h2

/-- Polynomial realization $\Phi_n(X) \in F[X_1, \dots, X_n]$ of the Cantor integer encoding
(`main.tex:598-607`). -/
noncomputable def cantorIntPoly (F : Type*) [CommRing F] : ∀ n : ℕ, MvPolynomial (Fin n) F
  | 0 => 0
  | 1 => 2 * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
  | n + 2 =>
    let u := MvPolynomial.rename Fin.castSucc (cantorIntPoly F (n + 1))
    let v := 2 * MvPolynomial.X (Fin.last (n + 1)) ^ 2 - MvPolynomial.X (Fin.last (n + 1))
    (u + v) ^ 2 + v

private theorem eval_cantorIntPoly_intCast {F : Type*} [CommRing F] :
    ∀ {n : ℕ} (z : Fin n → ℤ),
      MvPolynomial.eval (fun i ↦ (z i : F)) (cantorIntPoly F n) = (cantorIntVal z : F)
  | 0, _ => by simp [cantorIntPoly, cantorIntVal]
  | 1, z => by
    simp [cantorIntPoly, cantorIntVal, phiInt]
  | n + 2, z => by
    have hren :
        MvPolynomial.eval (fun i : Fin (n + 2) ↦ (z i : F))
          (MvPolynomial.rename Fin.castSucc (cantorIntPoly F (n + 1))) =
        (cantorIntVal (Fin.init z) : F) := by
      rw [MvPolynomial.eval_rename]
      exact eval_cantorIntPoly_intCast (Fin.init z)
    simp only [cantorIntPoly, cantorIntVal, psiInt, phiInt, map_add, map_sub, map_mul, map_pow,
      map_ofNat, MvPolynomial.eval_X, hren]
    push_cast
    ring

/-- Upper bound half of Observation 3.1 over any characteristic-zero field `F`. -/
theorem dccFieldOn_intPromise_exactEqualitySet_le_two {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    dccFieldOn (intPromise F n) (exactEqualitySet F n) ≤ 2 := by
  classical
  let C : ZeroTestDetProtocol F n :=
    .node .alice (cantorIntPoly F n) 1
      (.leaf false)
      (.node .bob (cantorIntPoly F n) (MvPolynomial.X 0 - MvPolynomial.X 1)
        (.leaf true) (.leaf false))
  have hcost : C.cost = 2 := by simp [C]
  refine (dccFieldOn_le_of_recognizesOn C fun u hu ↦ ?_).trans (by simp [hcost])
  choose zx hzx using hu.1
  choose zy hzy using hu.2
  have hu1 : u.1 = fun i ↦ (zx i : F) := funext hzx
  have hu2 : u.2 = fun j ↦ (zy j : F) := funext hzy
  have h10 : (1 : F) ≠ 0 := one_ne_zero
  rw [ZeroTestDetProtocol.eval_eq_evalFrom_of_eq _ (Fin.elim0 : Fin 0 → F)]
  simp only [C, ZeroTestProtocolTree.evalFrom_node, ZeroTestProtocolTree.evalFrom_leaf,
    map_one, h10, ↓reduceIte, map_sub, MvPolynomial.eval_X]
  have hs0 :
      Fin.snoc (α := fun _ ↦ F)
        (Fin.snoc (α := fun _ ↦ F) (Fin.elim0 : Fin 0 → F)
          (MvPolynomial.eval u.1 (cantorIntPoly F n)))
        (MvPolynomial.eval u.2 (cantorIntPoly F n)) (0 : Fin 2) =
      MvPolynomial.eval u.1 (cantorIntPoly F n) := by simp [Fin.snoc]
  have hs1 :
      Fin.snoc (α := fun _ ↦ F)
        (Fin.snoc (α := fun _ ↦ F) (Fin.elim0 : Fin 0 → F)
          (MvPolynomial.eval u.1 (cantorIntPoly F n)))
        (MvPolynomial.eval u.2 (cantorIntPoly F n)) (1 : Fin 2) =
      MvPolynomial.eval u.2 (cantorIntPoly F n) := by simp [Fin.snoc]
  rw [hs0, hs1, hu1, hu2, eval_cantorIntPoly_intCast, eval_cantorIntPoly_intCast, sub_eq_zero,
    Int.cast_inj]
  by_cases hc : cantorIntVal zx = cantorIntVal zy
  · simp only [hc, ↓reduceIte, true_iff, mem_exactEqualitySet, hu1, hu2]
    rw [cantorIntVal_injective hc]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true, false_iff, mem_exactEqualitySet,
      hu1, hu2]
    intro heq
    apply hc
    congr 1
    ext i
    exact Int.cast_injective (congrFun heq i)

/-- **Observation 3.1 over $\mathbb{R}$ (`obs:eq-integers`, `main.tex:567-627`)**: for every
$n \ge 1$, under the integer promise $X, Y \in \mathbb{Z}^n$, exact equality over $\mathbb{R}$ has
deterministic communication complexity $2$. -/
theorem dccRealOn_intPromise_exactEqualitySet {n : ℕ} (hn : 1 ≤ n) :
    dccRealOn (intPromise ℝ n) (exactEqualitySet ℝ n) = 2 := by
  refine le_antisymm
    ((dccRealOn_le_dccFieldOn _ _).trans (dccFieldOn_intPromise_exactEqualitySet_le_two n)) ?_
  refine le_iInf₂ fun C hC ↦ ?_
  by_contra hlt
  have hcost1 : C.cost ≤ 1 := by
    have : (C.cost : ℕ∞) < 2 := not_le.mp hlt
    exact_mod_cast Nat.lt_succ_iff.mp (show C.cost < 2 from by exact_mod_cast this)
  let v0 : Fin n → ℝ := fun _ ↦ (0 : ℤ)
  let v1 : Fin n → ℝ := fun _ ↦ (1 : ℤ)
  have hv_ne : v0 ≠ v1 := by
    intro heq
    have h01 := congrFun heq ⟨0, hn⟩
    norm_num [v0, v1] at h01
  have hp00 : (v0, v0) ∈ intPromise ℝ n := ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
  have hp01 : (v0, v1) ∈ intPromise ℝ n := ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨1, rfl⟩⟩
  have hp10 : (v1, v0) ∈ intPromise ℝ n := ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
  -- Any tree of cost `≤ 1` depends on at most one party's input!
  cases C with
  | leaf acc =>
    have h1 := (hC (v0, v0) hp00).mpr rfl
    have h2 : RealDetProtocol.eval (.leaf acc) (v0, v1) = true := h1
    exact hv_ne ((hC (v0, v1) hp01).mp h2)
  | node sp msg test ltC eqC gtC =>
    simp only [RealProtocolTree.cost_node] at hcost1
    have hlt0 : ltC.cost = 0 := by omega
    have heq0 : eqC.cost = 0 := by omega
    have hgt0 : gtC.cost = 0 := by omega
    have hleaf_const {T : RealProtocolTree n 1} (h0 : T.cost = 0)
        (tr : Fin 1 → ℝ) (u w : (Fin n → ℝ) × (Fin n → ℝ)) :
        T.evalFrom tr u = T.evalFrom tr w := by
      cases T with
      | leaf _ => rfl
      | node _ _ _ _ _ _ => simp at h0
    cases sp with
    | alice =>
      have heval_eq :
          RealDetProtocol.eval (.node .alice msg test ltC eqC gtC) (v0, v0) =
            RealDetProtocol.eval (.node .alice msg test ltC eqC gtC) (v0, v1) := by
        simp only [RealDetProtocol.eval_node, RealProtocolTree.evalFrom_node]
        split_ifs
        · exact hleaf_const hlt0 _ _ _
        · exact hleaf_const heq0 _ _ _
        · exact hleaf_const hgt0 _ _ _
      have hacc := (hC (v0, v0) hp00).mpr rfl
      rw [heval_eq] at hacc
      exact hv_ne ((hC (v0, v1) hp01).mp hacc)
    | bob =>
      have heval_eq :
          RealDetProtocol.eval (.node .bob msg test ltC eqC gtC) (v0, v0) =
            RealDetProtocol.eval (.node .bob msg test ltC eqC gtC) (v1, v0) := by
        simp only [RealDetProtocol.eval_node, RealProtocolTree.evalFrom_node]
        split_ifs
        · exact hleaf_const hlt0 _ _ _
        · exact hleaf_const heq0 _ _ _
        · exact hleaf_const hgt0 _ _ _
      have hacc := (hC (v0, v0) hp00).mpr rfl
      rw [heval_eq] at hacc
      exact hv_ne.symm ((hC (v1, v0) hp10).mp hacc)

/-- **Observation 3.1 over $\mathbb{C}$ (`obs:eq-integers`, `main.tex:567-627`)**: for every
$n \ge 1$, under the integer promise $X, Y \in \mathbb{Z}^n$, exact equality over $\mathbb{C}$ has
deterministic communication complexity $2$. -/
theorem dccComplexOn_intPromise_exactEqualitySet {n : ℕ} (hn : 1 ≤ n) :
    dccComplexOn (intPromise ℂ n) (exactEqualitySet ℂ n) = 2 := by
  refine le_antisymm (dccFieldOn_intPromise_exactEqualitySet_le_two n) ?_
  refine le_iInf₂ fun C hC ↦ ?_
  by_contra hlt
  have hcost1 : C.cost ≤ 1 := by
    have : (C.cost : ℕ∞) < 2 := not_le.mp hlt
    exact_mod_cast Nat.lt_succ_iff.mp (show C.cost < 2 from by exact_mod_cast this)
  let v0 : Fin n → ℂ := fun _ ↦ (0 : ℤ)
  let v1 : Fin n → ℂ := fun _ ↦ (1 : ℤ)
  have hv_ne : v0 ≠ v1 := by
    intro heq
    have h01 := congrFun heq ⟨0, hn⟩
    norm_num [v0, v1] at h01
  have hp00 : (v0, v0) ∈ intPromise ℂ n := ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
  have hp01 : (v0, v1) ∈ intPromise ℂ n := ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ ⟨1, rfl⟩⟩
  have hp10 : (v1, v0) ∈ intPromise ℂ n := ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
  cases C with
  | leaf acc =>
    have h1 := (hC (v0, v0) hp00).mpr rfl
    exact hv_ne ((hC (v0, v1) hp01).mp h1)
  | node sp msg test zC nzC =>
    simp only [ZeroTestProtocolTree.cost_node] at hcost1
    have hz0 : zC.cost = 0 := by omega
    have hnz0 : nzC.cost = 0 := by omega
    have hleaf_const {T : ZeroTestProtocolTree ℂ n 1} (h0 : T.cost = 0)
        (tr : Fin 1 → ℂ) (u w : (Fin n → ℂ) × (Fin n → ℂ)) :
        T.evalFrom tr u = T.evalFrom tr w := by
      cases T with
      | leaf _ => rfl
      | node _ _ _ _ _ => simp at h0
    cases sp with
    | alice =>
      have heval_eq :
          ZeroTestDetProtocol.eval (.node .alice msg test zC nzC) (v0, v0) =
            ZeroTestDetProtocol.eval (.node .alice msg test zC nzC) (v0, v1) := by
        simp only [ZeroTestDetProtocol.eval_node, ZeroTestProtocolTree.evalFrom_node]
        split_ifs
        · exact hleaf_const hz0 _ _ _
        · exact hleaf_const hnz0 _ _ _
      have hacc := (hC (v0, v0) hp00).mpr rfl
      rw [heval_eq] at hacc
      exact hv_ne ((hC (v0, v1) hp01).mp hacc)
    | bob =>
      have heval_eq :
          ZeroTestDetProtocol.eval (.node .bob msg test zC nzC) (v0, v0) =
            ZeroTestDetProtocol.eval (.node .bob msg test zC nzC) (v1, v0) := by
        simp only [ZeroTestDetProtocol.eval_node, ZeroTestProtocolTree.evalFrom_node]
        split_ifs
        · exact hleaf_const hz0 _ _ _
        · exact hleaf_const hnz0 _ _ _
      have hacc := (hC (v0, v0) hp00).mpr rfl
      rw [heval_eq] at hacc
      exact hv_ne.symm ((hC (v1, v0) hp10).mp hacc)

/-! ### Observation 3.2: Unordered Equality Reduces to Exact Equality (`main.tex:633-685`) -/

private theorem multiset_map_univ_eq_iff_perm {α : Type*} :
    ∀ {n : ℕ} (x y : Fin n → α),
      Multiset.map x Finset.univ.val = Multiset.map y Finset.univ.val ↔
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x i = y (σ i)
  | 0, _, _ => by
    exact ⟨fun _ ↦ ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩, fun _ ↦ rfl⟩
  | n + 1, x, y => by
    have huniv : (Finset.univ : Finset (Fin (n + 1))).val =
        (0 : Fin (n + 1)) ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ := by
      simpa using Fin.univ_succ (n := n) |> congrArg Finset.val
    refine ⟨fun hmap ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
    · have hx0 : x 0 ∈ Multiset.map y (Finset.univ : Finset (Fin (n + 1))).val := by
        rw [← hmap]
        exact Multiset.mem_map_of_mem x (Finset.mem_def.mp (Finset.mem_univ (0 : Fin (n + 1))))
      obtain ⟨j₀, _, hyj0⟩ := Multiset.mem_map.mp hx0
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
      let y' : Fin (n + 1) → α := y ∘ τ
      have hy'0 : y' 0 = x 0 := by simp [y', τ, hyj0]
      have htau_univ :
          Multiset.map τ (Finset.univ : Finset (Fin (n + 1))).val =
            (Finset.univ : Finset (Fin (n + 1))).val := by
        have hfin : Finset.map τ.toEmbedding Finset.univ = Finset.univ := by
          ext k; simp
        exact congrArg Finset.val hfin
      have hmap' : Multiset.map x (Finset.univ : Finset (Fin (n + 1))).val =
          Multiset.map y' (Finset.univ : Finset (Fin (n + 1))).val := by
        dsimp [y']
        rw [← Multiset.map_map, htau_univ, hmap]
      rw [huniv, Multiset.map_cons, Multiset.map_cons, hy'0, Multiset.cons_inj_right,
        Multiset.map_map, Multiset.map_map] at hmap'
      obtain ⟨σ₀, hσ₀⟩ := (multiset_map_univ_eq_iff_perm (x ∘ Fin.succ) (y' ∘ Fin.succ)).mp hmap'
      let σ_lift : Equiv.Perm (Fin (n + 1)) :=
        { toFun := Fin.cases 0 (fun i ↦ (σ₀ i).succ)
          invFun := Fin.cases 0 (fun i ↦ (σ₀.symm i).succ)
          left_inv := fun k ↦ by rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
          right_inv := fun k ↦ by rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp }
      refine ⟨σ_lift.trans τ, fun k ↦ ?_⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · simpa [σ_lift, y'] using hy'0.symm
      · simpa [σ_lift, y', Function.comp_apply] using hσ₀ i
    · have hσ_univ :
          Multiset.map σ (Finset.univ : Finset (Fin (n + 1))).val =
            (Finset.univ : Finset (Fin (n + 1))).val := by
        have hfin : Finset.map σ.toEmbedding Finset.univ = Finset.univ := by ext k; simp
        exact congrArg Finset.val hfin
      have hx_eq : x = y ∘ σ := funext hσ
      rw [hx_eq, ← Multiset.map_map, hσ_univ]

/-- Vieta's elementary symmetric characterization of `unorderedEqualitySet` (`main.tex:660-677`):
over any integral domain $F$, $(X, Y) \in V(\mathsf{UEQ}_n)$ iff $\mathsf{ESym}_{n,k}(X) =
\mathsf{ESym}_{n,k}(Y)$ for all $1 \le k \le n$. -/
theorem mem_unorderedEqualitySet_iff_esymm {F : Type*} [CommRing F] [IsDomain F] {n : ℕ}
    (u : (Fin n → F) × (Fin n → F)) :
    u ∈ unorderedEqualitySet F n ↔
      ∀ j : Fin n,
        MvPolynomial.eval u.1 (MvPolynomial.esymm (Fin n) F (j.1 + 1)) =
          MvPolynomial.eval u.2 (MvPolynomial.esymm (Fin n) F (j.1 + 1)) := by
  rw [mem_unorderedEqualitySet_iff]
  refine ⟨fun ⟨σ, hσ⟩ k ↦ ?_, fun hesymm ↦ ?_⟩
  · have hu_eq : u.1 = u.2 ∘ σ := funext hσ
    rw [hu_eq, ← MvPolynomial.eval_rename, MvPolynomial.rename_esymm]
  · let mx : Multiset F := Finset.univ.val.map u.1
    let my : Multiset F := Finset.univ.val.map u.2
    have hcard_x : mx.card = n := by simp [mx]
    have hcard_y : my.card = n := by simp [my]
    have hpoly_eq :
        (mx.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
          (my.map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcard_x, hcard_y]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
        have hk_lt : k < n := by omega
        have hex (w : Fin n → F) :
            (Finset.univ.val.map w).esymm (k + 1) =
              MvPolynomial.eval w (MvPolynomial.esymm (Fin n) F (k + 1)) := by
          rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) F (k + 1) w,
            MvPolynomial.aeval_eq_eval]
        rw [hex u.1, hex u.2, hesymm ⟨k, hk_lt⟩]
    have hm_eq : mx = my := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C mx, hpoly_eq,
        Polynomial.roots_multiset_prod_X_sub_C my]
    exact (multiset_map_univ_eq_iff_perm u.1 u.2).mp hm_eq

/-- **Observation 3.2 (`obs:unordered-equality`, deterministic over any field `F`,
`main.tex:633-685`)**: $\mathrm{DCC}_F(V(\mathsf{UEQ}_n)) \le \mathrm{DCC}_F(V(X - Y))$. -/
theorem dccField_unorderedEqualitySet_le (F : Type*) [Field F] (n : ℕ) :
    dccField (unorderedEqualitySet F n) ≤ dccField (exactEqualitySet F n) := by
  let esymMap : Fin n → MvPolynomial (Fin n) F := fun j ↦ MvPolynomial.esymm (Fin n) F (j.1 + 1)
  have hpre : unorderedEqualitySet F n = evalPolyPair esymMap esymMap ⁻¹' exactEqualitySet F n := by
    ext u
    rw [mem_unorderedEqualitySet_iff_esymm]
    simp [esymMap, funext_iff]
  rw [hpre]
  exact dccField_preimage_le esymMap esymMap (exactEqualitySet F n)

/-- **Observation 3.2 (`obs:unordered-equality`, probabilistic over any field `F`,
`main.tex:633-685`)**: $\mathrm{PCC}_F(V(\mathsf{UEQ}_n)) \le \mathrm{PCC}_F(V(X - Y))$. -/
theorem pccField_unorderedEqualitySet_le (F : Type*) [Field F] (n : ℕ) :
    pccField (unorderedEqualitySet F n) ≤ pccField (exactEqualitySet F n) := by
  let esymMap : Fin n → MvPolynomial (Fin n) F := fun j ↦ MvPolynomial.esymm (Fin n) F (j.1 + 1)
  have hpre : unorderedEqualitySet F n = evalPolyPair esymMap esymMap ⁻¹' exactEqualitySet F n := by
    ext u
    rw [mem_unorderedEqualitySet_iff_esymm]
    simp [esymMap, funext_iff]
  rw [hpre]
  exact pccField_preimage_le esymMap esymMap (exactEqualitySet F n)

/-- **Observation 3.2 over $\mathbb{R}$ (deterministic)**:
$\mathrm{DCC}_{\mathbb{R}}(V(\mathsf{UEQ}_n)) \le \mathrm{DCC}_{\mathbb{R}}(V(X - Y))$. -/
theorem dccReal_unorderedEqualitySet_le (n : ℕ) :
    dccReal (unorderedEqualitySet ℝ n) ≤ dccReal (exactEqualitySet ℝ n) := by
  let esymMap : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦ MvPolynomial.esymm (Fin n) ℝ (j.1 + 1)
  have hpre : unorderedEqualitySet ℝ n = evalPolyPair esymMap esymMap ⁻¹' exactEqualitySet ℝ n := by
    ext u
    rw [mem_unorderedEqualitySet_iff_esymm]
    simp [esymMap, funext_iff]
  rw [hpre]
  exact dccReal_preimage_le esymMap esymMap (exactEqualitySet ℝ n)

/-- **Observation 3.2 over $\mathbb{R}$ (probabilistic)**:
$\mathrm{PCC}_{\mathbb{R}}(V(\mathsf{UEQ}_n)) \le \mathrm{PCC}_{\mathbb{R}}(V(X - Y))$. -/
theorem pccReal_unorderedEqualitySet_le (n : ℕ) :
    pccReal (unorderedEqualitySet ℝ n) ≤ pccReal (exactEqualitySet ℝ n) := by
  let esymMap : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦ MvPolynomial.esymm (Fin n) ℝ (j.1 + 1)
  have hpre : unorderedEqualitySet ℝ n = evalPolyPair esymMap esymMap ⁻¹' exactEqualitySet ℝ n := by
    ext u
    rw [mem_unorderedEqualitySet_iff_esymm]
    simp [esymMap, funext_iff]
  rw [hpre]
  exact pccReal_preimage_le esymMap esymMap (exactEqualitySet ℝ n)

/-- Probabilistic upper bound $\mathrm{PCC}_{\mathbb{R}}(V(\mathsf{UEQ}_n)) \le 2$
(`main.tex:202, 650`). -/
theorem pccReal_unorderedEqualitySet_le_two (n : ℕ) :
    pccReal (unorderedEqualitySet ℝ n) ≤ 2 :=
  (pccReal_unorderedEqualitySet_le n).trans (pccReal_exactEqualitySet_le_two n)

/-- Probabilistic upper bound $\mathrm{PCC}_{\mathbb{C}}(V(\mathsf{UEQ}_n)) \le 2$
(`main.tex:202, 650`). -/
theorem pccComplex_unorderedEqualitySet_le_two (n : ℕ) :
    pccComplex (unorderedEqualitySet ℂ n) ≤ 2 :=
  (pccField_unorderedEqualitySet_le ℂ n).trans (pccComplex_exactEqualitySet_le_two n)


end Papers.arxiv_2609_17082

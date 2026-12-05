module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30662.LevelPersistence
public import Papers.arxiv_2610_30662.LevelTenSummary

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Ramanujan Property of the Aleshin Level Graphs from Level Ten

This module formalizes Theorem `\ref{thm:aleshin-nonramanujan}` from Section 5
(`\ref{sec:nonramanujan}`) of Kharlampovich and Vdovina (`arXiv:2610.30662`): via an exact integer
recursion and Rayleigh-quotient certificate at level $m = 10$, $A_{10}$ has a nonconstant real
eigenvalue $\lambda \ge \frac{572\,251\,333\,403\,184}{127\,833\,554\,901\,040} >
\frac{179}{40} > 2\sqrt{5}$ strictly below $6$, so by `aleshinAdj_eigenvalue_persistence` the
degree-six Aleshin level graph $A_n$ fails the Ramanujan bound for every $n \ge 10$.

## Main declarations

- **Level-10 certificate and Theorem `\ref{thm:aleshin-nonramanujan}`**:
  `LevelTree`, `LevelTree.toVec`, `levelParityTree`, `levelTenParity`, `levelTenRecPair`,
  `levelTenRecSeq`, `levelTenMoment`, `levelTenCertVec`, `levelTenDenom`, `levelTenNumer`,
  `levelTen_rayleigh_gt_two_sqrt_five`, `aleshin_level_ten_eigenvalue`,
  `aleshin_not_ramanujan_of_bellaterra`, `aleshin_not_ramanujan`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`), Section 5 (lines 1035–1133):
- `\ref{thm:aleshin-nonramanujan}` (`\eqref{eq:level10-blocks}`–`\eqref{eq:level10-numerator}`):
  `levelTenMoment`, `levelTenDenom`, `levelTenNumer`, `aleshin_level_ten_eigenvalue`,
  `aleshin_not_ramanujan_of_bellaterra`, `aleshin_not_ramanujan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open Finset Matrix
open scoped InnerProductSpace

/-! ### 3. Exact Level-10 Certificate and Theorem `\ref{thm:aleshin-nonramanujan}` -/

section LevelTenCertificate

/-- Complete binary tree of depth $m$ storing $2^m$ values indexed by words in $V_m = \{0, 1\}^m$,
matching the recursive wreath decomposition of the binary tree $X^*$. -/
inductive LevelTree.{u} (α : Type u) : ℕ → Type u
  | leaf : α → LevelTree α 0
  | node : ∀ {m : ℕ}, LevelTree α m → LevelTree α m → LevelTree α (m + 1)

namespace LevelTree

/-- Evaluation of a depth-$m$ `LevelTree` on a binary word $w \in V_m$. -/
def toVec {α : Type*} : ∀ {m : ℕ}, LevelTree α m → WordVec m → α
  | 0, leaf x, _ => x
  | _ + 1, node L R, w => if w.head = 0 then L.toVec w.tail else R.toVec w.tail

/-- Evaluation of `node L R` on `0 ::ᵥ ws` selects the left subtree `L`. -/
@[simp]
theorem toVec_node_zero {α : Type*} {m : ℕ} (L R : LevelTree α m) (ws : WordVec m) :
    (node L R).toVec (0 ::ᵥ ws) = L.toVec ws := rfl

/-- Evaluation of `node L R` on `1 ::ᵥ ws` selects the right subtree `R`. -/
@[simp]
theorem toVec_node_one {α : Type*} {m : ℕ} (L R : LevelTree α m) (ws : WordVec m) :
    (node L R).toVec (1 ::ᵥ ws) = R.toVec ws := rfl

/-- Entrywise addition of two depth-$m$ integer trees. -/
def add : ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m → LevelTree Int m
  | 0, leaf x, leaf y => leaf (x + y)
  | _ + 1, node L₁ R₁, node L₂ R₂ => node (add L₁ L₂) (add R₁ R₂)

/-- Entrywise subtraction of two depth-$m$ integer trees. -/
def sub : ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m → LevelTree Int m
  | 0, leaf x, leaf y => leaf (x - y)
  | _ + 1, node L₁ R₁, node L₂ R₂ => node (sub L₁ L₂) (sub R₁ R₂)

/-- Entrywise scalar multiplication of a depth-$m$ integer tree. -/
def smul (c : Int) : ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m
  | 0, leaf x => leaf (c * x)
  | _ + 1, node L R => node (smul c L) (smul c R)

/-- Sum of all $2^m$ entries of a depth-$m$ integer tree. -/
def sum : ∀ {m : ℕ}, LevelTree Int m → Int
  | 0, leaf x => x
  | _ + 1, node L R => sum L + sum R

/-- Inner product $\sum_{w \in V_m} t_1(w) t_2(w)$ of two depth-$m$ integer trees. -/
def dot : ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m → Int
  | 0, leaf x, leaf y => x * y
  | _ + 1, node L₁ R₁, node L₂ R₂ => dot L₁ L₂ + dot R₁ R₂

@[simp]
theorem toVec_add {m : ℕ} (t₁ t₂ : LevelTree Int m) (w : WordVec m) :
    (add t₁ t₂).toVec w = t₁.toVec w + t₂.toVec w := by
  induction m with
  | zero =>
    cases t₁; cases t₂; rfl
  | succ m ih =>
    cases t₁ with
    | node L₁ R₁ =>
      cases t₂ with
      | node L₂ R₂ =>
        obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
        fin_cases x <;> simp [add, ih]

@[simp]
theorem toVec_sub {m : ℕ} (t₁ t₂ : LevelTree Int m) (w : WordVec m) :
    (sub t₁ t₂).toVec w = t₁.toVec w - t₂.toVec w := by
  induction m with
  | zero =>
    cases t₁; cases t₂; rfl
  | succ m ih =>
    cases t₁ with
    | node L₁ R₁ =>
      cases t₂ with
      | node L₂ R₂ =>
        obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
        fin_cases x <;> simp [sub, ih]

@[simp]
theorem toVec_smul (c : Int) {m : ℕ} (t : LevelTree Int m) (w : WordVec m) :
    (smul c t).toVec w = c * t.toVec w := by
  induction m with
  | zero =>
    cases t; rfl
  | succ m ih =>
    cases t with
    | node L R =>
      obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
      fin_cases x <;> simp [smul, ih]

theorem sum_eq_sum_toVec {m : ℕ} (t : LevelTree Int m) :
    t.sum = ∑ w : WordVec m, t.toVec w := by
  induction m with
  | zero =>
    cases t with
    | leaf x =>
      have huniv : (Finset.univ : Finset (WordVec 0)) = {List.Vector.nil} := by
        ext w; simp [Subsingleton.elim w List.Vector.nil]
      simp [sum, toVec, huniv]
  | succ m ih =>
    cases t with
    | node L R =>
      have heq : ∑ w : WordVec (m + 1), (node L R).toVec w =
          ∑ p : Fin 2 × WordVec m, (node L R).toVec (p.1 ::ᵥ p.2) := by
        refine Fintype.sum_equiv
          { toFun := fun w ↦ (w.head, w.tail)
            invFun := fun p ↦ p.1 ::ᵥ p.2
            left_inv := fun w ↦ by
              obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
              rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun w ↦ ?_
        obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
        rfl
      rw [heq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [sum, ih]

theorem dot_eq_sum_mul {m : ℕ} (t₁ t₂ : LevelTree Int m) :
    dot t₁ t₂ = ∑ w : WordVec m, t₁.toVec w * t₂.toVec w := by
  induction m with
  | zero =>
    cases t₁ with
    | leaf x =>
      cases t₂ with
      | leaf y =>
        have huniv : (Finset.univ : Finset (WordVec 0)) = {List.Vector.nil} := by
          ext w; simp [Subsingleton.elim w List.Vector.nil]
        simp [dot, toVec, huniv]
  | succ m ih =>
    cases t₁ with
    | node L₁ R₁ =>
      cases t₂ with
      | node L₂ R₂ =>
        have heq : ∑ w : WordVec (m + 1), (node L₁ R₁).toVec w * (node L₂ R₂).toVec w =
            ∑ p : Fin 2 × WordVec m,
              (node L₁ R₁).toVec (p.1 ::ᵥ p.2) * (node L₂ R₂).toVec (p.1 ::ᵥ p.2) := by
          refine Fintype.sum_equiv
            { toFun := fun w ↦ (w.head, w.tail)
              invFun := fun p ↦ p.1 ::ᵥ p.2
              left_inv := fun w ↦ by
                obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
                rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun w ↦ ?_
          obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
          rfl
        rw [heq, Fintype.sum_prod_type, Fin.sum_univ_two]
        simp [dot, ih]

/-- Forward pullback $w \mapsto t(s(w))$ of an Aleshin generator $s \in \{a, b, c\}$ on a
depth-$m$ tree, implementing the wreath recursion `\eqref{eq:aleshin}`
(`\eqref{eq:level10-blocks}`). -/
def actFwd : AutomatonState → ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m
  | _, 0, leaf x => leaf x
  | .a, _ + 1, node L R => node (actFwd .c R) (actFwd .b L)
  | .b, _ + 1, node L R => node (actFwd .b R) (actFwd .c L)
  | .c, _ + 1, node L R => node (actFwd .a L) (actFwd .a R)

/-- Inverse pullback $w \mapsto t(s^{-1}(w))$ of an Aleshin generator $s \in \{a, b, c\}$ on a
depth-$m$ tree. -/
def actInv : AutomatonState → ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m
  | _, 0, leaf x => leaf x
  | .a, _ + 1, node L R => node (actInv .b R) (actInv .c L)
  | .b, _ + 1, node L R => node (actInv .c R) (actInv .b L)
  | .c, _ + 1, node L R => node (actInv .a L) (actInv .a R)

/-- Evaluation of `actFwd s t` agrees with precomposition by `aleshinLevelPerm m s`. -/
theorem toVec_actFwd {m : ℕ} (s : AutomatonState) (t : LevelTree Int m) (w : WordVec m) :
    (actFwd s t).toVec w = t.toVec (aleshinLevelPerm m s w) := by
  induction m generalizing s with
  | zero =>
    cases t; rfl
  | succ m ih =>
    cases t with
    | node L R =>
      obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
      have hperm : ∀ (t' : AutomatonState) (y : Fin 2) (zs : WordVec m),
          aleshinLevelPerm (m + 1) t' (y ::ᵥ zs) =
            aleshinAutomaton.output t' y ::ᵥ
              aleshinLevelPerm m (aleshinAutomaton.step t' y) zs := by
        intro t' y zs
        apply Subtype.ext
        rfl
      cases s <;> fin_cases x <;>
        simp [actFwd, hperm, aleshinAutomaton_output_def, aleshinAutomaton_step_def,
          bitSwap_def, ih]

/-- Evaluation of `actInv s t` agrees with precomposition by `(aleshinLevelPerm m s)⁻¹`. -/
theorem toVec_actInv {m : ℕ} (s : AutomatonState) (t : LevelTree Int m) (w : WordVec m) :
    (actInv s t).toVec w = t.toVec ((aleshinLevelPerm m s)⁻¹ w) := by
  induction m generalizing s with
  | zero =>
    cases t; rfl
  | succ m ih =>
    cases t with
    | node L R =>
      obtain ⟨x, ws, rfl⟩ := List.Vector.exists_eq_cons w
      have hperm : ∀ (t' : AutomatonState) (y : Fin 2) (zs : WordVec m),
          aleshinLevelPerm (m + 1) t' (y ::ᵥ zs) =
            aleshinAutomaton.output t' y ::ᵥ
              aleshinLevelPerm m (aleshinAutomaton.step t' y) zs := by
        intro t' y zs
        apply Subtype.ext
        rfl
      have hinv_a0 : (aleshinLevelPerm (m + 1) .a)⁻¹ (0 ::ᵥ ws) =
          1 ::ᵥ (aleshinLevelPerm m .b)⁻¹ ws := by
        apply (aleshinLevelPerm (m + 1) .a).injective
        rw [hperm]
        simp [aleshinAutomaton_output_def, aleshinAutomaton_step_def, bitSwap_def]
      have hinv_a1 : (aleshinLevelPerm (m + 1) .a)⁻¹ (1 ::ᵥ ws) =
          0 ::ᵥ (aleshinLevelPerm m .c)⁻¹ ws := by
        apply (aleshinLevelPerm (m + 1) .a).injective
        rw [hperm]
        simp [aleshinAutomaton_output_def, aleshinAutomaton_step_def, bitSwap_def]
      have hinv_b0 : (aleshinLevelPerm (m + 1) .b)⁻¹ (0 ::ᵥ ws) =
          1 ::ᵥ (aleshinLevelPerm m .c)⁻¹ ws := by
        apply (aleshinLevelPerm (m + 1) .b).injective
        rw [hperm]
        simp [aleshinAutomaton_output_def, aleshinAutomaton_step_def, bitSwap_def]
      have hinv_b1 : (aleshinLevelPerm (m + 1) .b)⁻¹ (1 ::ᵥ ws) =
          0 ::ᵥ (aleshinLevelPerm m .b)⁻¹ ws := by
        apply (aleshinLevelPerm (m + 1) .b).injective
        rw [hperm]
        simp [aleshinAutomaton_output_def, aleshinAutomaton_step_def, bitSwap_def]
      have hinv_c0 : (aleshinLevelPerm (m + 1) .c)⁻¹ (0 ::ᵥ ws) =
          0 ::ᵥ (aleshinLevelPerm m .a)⁻¹ ws := by
        apply (aleshinLevelPerm (m + 1) .c).injective
        rw [hperm]
        simp [aleshinAutomaton_output_def, aleshinAutomaton_step_def]
      have hinv_c1 : (aleshinLevelPerm (m + 1) .c)⁻¹ (1 ::ᵥ ws) =
          1 ::ᵥ (aleshinLevelPerm m .a)⁻¹ ws := by
        apply (aleshinLevelPerm (m + 1) .c).injective
        rw [hperm]
        simp [aleshinAutomaton_output_def, aleshinAutomaton_step_def]
      cases s <;> fin_cases x <;>
        simp [actInv, hinv_a0, hinv_a1, hinv_b0, hinv_b1, hinv_c0, hinv_c1, ih]

/-- Strict tree normalizer forcing every node and integer leaf to constructor WHNF so
multi-step kernel reductions evaluate in linear time without call-by-name duplication. -/
def force : ∀ {m : ℕ}, LevelTree Int m → LevelTree Int m
  | 0, leaf (Int.ofNat n) => leaf (Int.ofNat n)
  | 0, leaf (Int.negSucc n) => leaf (Int.negSucc n)
  | _ + 1, node L R =>
    match force L, force R with
    | L', R' =>
      match L', R' with
      | leaf a, leaf b => node (leaf a) (leaf b)
      | node LL LR, node RL RR => node (node LL LR) (node RL RR)

theorem force_eq {m : ℕ} (t : LevelTree Int m) : force t = t := by
  induction m with
  | zero =>
    cases t with
    | leaf x =>
      cases x <;> rfl
  | succ m ih =>
    cases t with
    | node L R =>
      simp only [force, ih]
      cases L <;> cases R <;> rfl

/-- Exact integer action of $K_m = P_a + P_b + P_c + P_a^{\mathsf{T}} + P_b^{\mathsf{T}} +
P_c^{\mathsf{T}}$ on a depth-$m$ integer tree. -/
def applyK {m : ℕ} (t : LevelTree Int m) : LevelTree Int m :=
  add (add (add (actInv .a t) (actInv .b t)) (actInv .c t))
    (add (add (actFwd .a t) (actFwd .b t)) (actFwd .c t))

/-- Real-valued action of `aleshinAdj m` agrees entrywise with `applyK t`. -/
theorem aleshinAdj_mulVec_toVec {m : ℕ} (t : LevelTree Int m) (w : WordVec m) :
    (aleshinAdj m *ᵥ fun u ↦ (t.toVec u : ℝ)) w = ((applyK t).toVec w : ℝ) := by
  simp only [aleshinAdj_def, aleshinDirAdj_def, aleshinPermMat_def, Matrix.add_mulVec,
    Matrix.transpose_add, permMat_transpose, permMat_mulVec, inv_inv, Pi.add_apply, applyK,
    toVec_add, toVec_actInv, toVec_actFwd, Int.cast_add]

theorem dot_add_left {m : ℕ} (t₁ t₂ t₃ : LevelTree Int m) :
    dot (add t₁ t₂) t₃ = dot t₁ t₃ + dot t₂ t₃ := by
  induction m with
  | zero =>
    cases t₁; cases t₂; cases t₃; exact add_mul _ _ _
  | succ m ih =>
    cases t₁; cases t₂; cases t₃
    simp only [add, dot, ih]
    ring

theorem dot_add_right {m : ℕ} (t₁ t₂ t₃ : LevelTree Int m) :
    dot t₁ (add t₂ t₃) = dot t₁ t₂ + dot t₁ t₃ := by
  induction m with
  | zero =>
    cases t₁; cases t₂; cases t₃; exact mul_add _ _ _
  | succ m ih =>
    cases t₁; cases t₂; cases t₃
    simp only [add, dot, ih]
    ring

theorem dot_smul_left {m : ℕ} (c : Int) (t₁ t₂ : LevelTree Int m) :
    dot (smul c t₁) t₂ = c * dot t₁ t₂ := by
  induction m with
  | zero =>
    cases t₁; cases t₂; exact mul_assoc _ _ _
  | succ m ih =>
    cases t₁; cases t₂
    simp only [smul, dot, ih, mul_add]

theorem dot_smul_right {m : ℕ} (c : Int) (t₁ t₂ : LevelTree Int m) :
    dot t₁ (smul c t₂) = c * dot t₁ t₂ := by
  induction m with
  | zero =>
    cases t₁; cases t₂
    dsimp [smul, dot]; ring
  | succ m ih =>
    cases t₁; cases t₂
    simp only [smul, dot, ih, mul_add]

theorem sum_add {m : ℕ} (t₁ t₂ : LevelTree Int m) :
    (add t₁ t₂).sum = t₁.sum + t₂.sum := by
  induction m with
  | zero =>
    cases t₁; cases t₂; rfl
  | succ m ih =>
    cases t₁; cases t₂
    simp only [add, sum, ih]; ring

theorem sum_smul {m : ℕ} (c : Int) (t : LevelTree Int m) :
    (smul c t).sum = c * t.sum := by
  induction m with
  | zero =>
    cases t; rfl
  | succ m ih =>
    cases t
    simp only [smul, sum, ih, mul_add]

theorem dot_applyK_symm {m : ℕ} (t₁ t₂ : LevelTree Int m) :
    dot (applyK t₁) t₂ = dot t₁ (applyK t₂) := by
  apply Int.cast_injective (α := ℝ)
  simp only [dot_eq_sum_mul, Int.cast_sum, Int.cast_mul, ← aleshinAdj_mulVec_toVec]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(isSymm_aleshinAdj m).apply i j]
  ring

end LevelTree

/-- Parity vector $\chi(x_1 \cdots x_m) = (-1)^{x_1 + \cdots + x_m}$ on $V_m$
(`\eqref{eq:level10-vector-recursion}`, line 1066). -/
def levelParityTree : (m : ℕ) → LevelTree Int m
  | 0 => LevelTree.leaf 1
  | m + 1 =>
    let t := levelParityTree m
    LevelTree.node t (LevelTree.smul (-1) t)

/-- The parity vector at level $m \ge 1$ has zero coordinate sum (`\chi \in H_m`, line 1068). -/
theorem sum_levelParityTree_succ (m : ℕ) : (levelParityTree (m + 1)).sum = 0 := by
  simp [levelParityTree, LevelTree.sum, LevelTree.sum_smul]

/-- Parity vector $u_0 = \chi \in \mathbb{Z}^{V_{10}}$ at level ten. -/
def levelTenParity : LevelTree Int 10 := levelParityTree 10

/-- Single step $(u_{k+1}, u_k) \mapsto (K_{10} u_{k+1} - 5 u_k, u_{k+1})$ of the three-term
Chebyshev-style recursion (`\eqref{eq:level10-vector-recursion}`, line 1070). -/
def levelTenStep (p : LevelTree Int 10 × LevelTree Int 10) :
    LevelTree Int 10 × LevelTree Int 10 :=
  match p with
  | (uNext, uCurr) =>
    (LevelTree.force (LevelTree.sub (LevelTree.applyK uNext) (LevelTree.smul 5 uCurr)), uNext)

/-- Linear-time state pair $(u_{k+1}, u_k)$ for the three-term Chebyshev-style recursion
$u_0 = \chi$, $u_1 = K u_0$, $u_{j+1} = K u_j - 5 u_{j-1}$
(`\eqref{eq:level10-vector-recursion}`, line 1070). -/
def levelTenRecPair : ℕ → LevelTree Int 10 × LevelTree Int 10
  | 0 => (LevelTree.applyK levelTenParity, levelTenParity)
  | k + 1 => levelTenStep (levelTenRecPair k)

/-- Three-term Chebyshev-style recursion $u_0 = \chi$, $u_1 = K u_0$,
$u_{j+1} = K u_j - 5 u_{j-1}$ (`\eqref{eq:level10-vector-recursion}`, line 1070). -/
def levelTenRecSeq : ℕ → LevelTree Int 10
  | 0 => levelTenParity
  | k + 1 => (levelTenRecPair k).1

private def LevelTree.toBinTree : ∀ {m : ℕ}, LevelTree Int m → BinTree
  | 0, .leaf x => .leaf x
  | _ + 1, .node L R => .node L.toBinTree R.toBinTree

private theorem toBinTree_add {m : ℕ} (t₁ t₂ : LevelTree Int m) :
    (LevelTree.add t₁ t₂).toBinTree = t₁.toBinTree.add t₂.toBinTree := by
  induction m with
  | zero => cases t₁; cases t₂; rfl
  | succ m ih => cases t₁; cases t₂; simp [LevelTree.add, LevelTree.toBinTree, ih]

private theorem toBinTree_sub {m : ℕ} (t₁ t₂ : LevelTree Int m) :
    (LevelTree.sub t₁ t₂).toBinTree = t₁.toBinTree.sub t₂.toBinTree := by
  induction m with
  | zero => cases t₁; cases t₂; rfl
  | succ m ih => cases t₁; cases t₂; simp [LevelTree.sub, LevelTree.toBinTree, ih]

private theorem toBinTree_smul (c : Int) {m : ℕ} (t : LevelTree Int m) :
    (LevelTree.smul c t).toBinTree = t.toBinTree.smul c := by
  induction m with
  | zero => cases t; rfl
  | succ m ih => cases t; simp [LevelTree.smul, LevelTree.toBinTree, ih]

private theorem toBinTree_sum {m : ℕ} (t : LevelTree Int m) :
    t.toBinTree.sum = t.sum := by
  induction m with
  | zero => cases t; rfl
  | succ m ih => cases t; simp [LevelTree.sum, LevelTree.toBinTree, ih]

private theorem toBinTree_dot {m : ℕ} (t₁ t₂ : LevelTree Int m) :
    t₁.toBinTree.dot t₂.toBinTree = LevelTree.dot t₁ t₂ := by
  induction m with
  | zero => cases t₁; cases t₂; rfl
  | succ m ih => cases t₁; cases t₂; simp [LevelTree.dot, LevelTree.toBinTree, ih]

private theorem toBinTree_actFwd (s : AutomatonState) {m : ℕ} (t : LevelTree Int m) :
    (LevelTree.actFwd s t).toBinTree = t.toBinTree.actFwd s := by
  induction m generalizing s with
  | zero => cases t; rfl
  | succ m ih =>
    cases t
    cases s <;> simp [LevelTree.actFwd, LevelTree.toBinTree, ih]

private theorem toBinTree_actInv (s : AutomatonState) {m : ℕ} (t : LevelTree Int m) :
    (LevelTree.actInv s t).toBinTree = t.toBinTree.actInv s := by
  induction m generalizing s with
  | zero => cases t; rfl
  | succ m ih =>
    cases t
    cases s <;> simp [LevelTree.actInv, LevelTree.toBinTree, ih]

private theorem toBinTree_applyK {m : ℕ} (t : LevelTree Int m) :
    (LevelTree.applyK t).toBinTree = t.toBinTree.applyK := by
  simp only [LevelTree.applyK, BinTree.applyK_def, toBinTree_add, toBinTree_actFwd,
    toBinTree_actInv]

private theorem toBinTree_levelTenParity :
    levelTenParity.toBinTree = binLevelTenParity := by
  have h : ∀ m : ℕ, (levelParityTree m).toBinTree =
      Nat.rec (.leaf 1) (fun _ acc ↦ .node acc (acc.smul (-1))) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [levelParityTree, LevelTree.toBinTree, toBinTree_smul, ih]
  exact h 10

private def levelTenIter : ℕ → LevelTree Int 10 × LevelTree Int 10 →
    LevelTree Int 10 × LevelTree Int 10
  | 0, p => p
  | k + 1, p => levelTenIter k (levelTenStep p)

private theorem levelTenIter_succ_right (k : ℕ) (p : LevelTree Int 10 × LevelTree Int 10) :
    levelTenIter (k + 1) p = levelTenStep (levelTenIter k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simpa only [levelTenIter] using ih (levelTenStep p)

private theorem toBinTree_levelTenIter (k : ℕ) (uNext uCurr : LevelTree Int 10) :
    binIter k (uNext.toBinTree, uCurr.toBinTree) =
      ((levelTenIter k (uNext, uCurr)).1.toBinTree,
       (levelTenIter k (uNext, uCurr)).2.toBinTree) := by
  induction k generalizing uNext uCurr with
  | zero => rfl
  | succ k ih =>
    simp only [binIter_succ, binStepPair_apply, levelTenIter, levelTenStep, BinTree.force_eq,
      LevelTree.force_eq, ← toBinTree_applyK, ← toBinTree_smul, ← toBinTree_sub]
    exact ih _ _

private theorem toBinTree_levelTenRecSeq_succ (k : ℕ) :
    (levelTenRecSeq (k + 1)).toBinTree = (binIter k binPair0).1 := by
  have hpair : ∀ m : ℕ,
      levelTenRecPair m =
        levelTenIter m (LevelTree.applyK levelTenParity, levelTenParity) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [levelTenRecPair, ihm, ← levelTenIter_succ_right]
  have h1 : (levelTenRecSeq (k + 1)).toBinTree =
      (levelTenIter k (LevelTree.applyK levelTenParity, levelTenParity)).1.toBinTree := by
    simpa only [levelTenRecSeq] using congrArg (fun p ↦ p.1.toBinTree) (hpair k)
  have hiter : (binIter k ((LevelTree.applyK levelTenParity).toBinTree,
      levelTenParity.toBinTree)).1 =
      (levelTenIter k (LevelTree.applyK levelTenParity, levelTenParity)).1.toBinTree :=
    congrArg Prod.fst (toBinTree_levelTenIter k (LevelTree.applyK levelTenParity) levelTenParity)
  rw [h1, ← hiter]
  simp only [binPair0_def, BinTree.force_eq, toBinTree_applyK, toBinTree_levelTenParity]

/-- Unnormalized certificate vector $w = (K_{10} + 4I) u_{13} = 4v \in \mathbb{Z}^{V_{10}}$
(`\eqref{eq:level10-vector-recursion}`, line 1072). -/
def levelTenCertVec : LevelTree Int 10 :=
  let u13 := levelTenRecSeq 13
  LevelTree.add (LevelTree.applyK u13) (LevelTree.smul 4 u13)

/-- Exact moments $\mu_j = \langle u_{13}, K_{10}^j u_{13} \rangle$ for $j \in \{0, 1, 2, 3\}$
(`\eqref{eq:level10-moments}`). -/
def levelTenMoment : ℕ → Int
  | 0 =>
    let u13 := levelTenRecSeq 13
    LevelTree.dot u13 u13
  | 1 =>
    let u13 := levelTenRecSeq 13
    LevelTree.dot u13 (LevelTree.applyK u13)
  | 2 =>
    let u13 := levelTenRecSeq 13
    LevelTree.dot u13 (LevelTree.applyK (LevelTree.applyK u13))
  | _ + 3 =>
    let u13 := levelTenRecSeq 13
    LevelTree.dot u13 (LevelTree.applyK (LevelTree.applyK (LevelTree.applyK u13)))

/-- Exact denominator $d = \langle v, v \rangle = 127\,833\,554\,901\,040$
(`\eqref{eq:level10-denominator}`). -/
def levelTenDenom : Int := 127833554901040

/-- Exact numerator $q = \langle v, K_{10} v \rangle = 572\,251\,333\,403\,184$
(`\eqref{eq:level10-numerator}`). -/
def levelTenNumer : Int := 572251333403184

/-- Combined tuple of moments and sums. -/
private def levelTenSummary : Int × Int × Int × Int × Int × Int :=
  let u13 := levelTenRecSeq 13
  let ku13 := LevelTree.applyK u13
  let k2u13 := LevelTree.applyK ku13
  (LevelTree.dot u13 u13,
   LevelTree.dot u13 ku13,
   LevelTree.dot ku13 ku13,
   LevelTree.dot ku13 k2u13,
   u13.sum,
   ku13.sum)

private theorem levelTenSummary_eq :
    levelTenSummary =
      (29696431560960, 122512824426880, 590091378026240, 2475085119410944, 0, 0) := by
  have hbin := binLevelTenSummary_eq
  rw [binLevelTenSummary_def] at hbin
  simp only [BinTree.force_eq, ← binIter_4_pair8_fst, ← binIter_12] at hbin
  dsimp only [levelTenSummary]
  simp only [← toBinTree_dot, ← toBinTree_sum, toBinTree_applyK, toBinTree_levelTenRecSeq_succ 12]
  exact hbin

/-- Exact moment $\mu_0 = 29\,696\,431\,560\,960$ (`\eqref{eq:level10-moments}`). -/
theorem levelTenMoment_zero : levelTenMoment 0 = 29696431560960 := by
  have h := congrArg Prod.fst levelTenSummary_eq
  simpa only [levelTenSummary, levelTenMoment] using h

/-- Exact moment $\mu_1 = 122\,512\,824\,426\,880$ (`\eqref{eq:level10-moments}`). -/
theorem levelTenMoment_one : levelTenMoment 1 = 122512824426880 := by
  have h := congrArg (fun x ↦ x.2.1) levelTenSummary_eq
  simpa only [levelTenSummary, levelTenMoment] using h

/-- Exact moment $\mu_2 = 590\,091\,378\,026\,240$ (`\eqref{eq:level10-moments}`). -/
theorem levelTenMoment_two : levelTenMoment 2 = 590091378026240 := by
  have h := congrArg (fun x ↦ x.2.2.1) levelTenSummary_eq
  have hsym : LevelTree.dot (levelTenRecSeq 13)
      (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13))) =
      LevelTree.dot (LevelTree.applyK (levelTenRecSeq 13))
        (LevelTree.applyK (levelTenRecSeq 13)) :=
    (LevelTree.dot_applyK_symm (levelTenRecSeq 13)
      (LevelTree.applyK (levelTenRecSeq 13))).symm
  simpa only [levelTenSummary, levelTenMoment, hsym] using h

/-- Exact moment $\mu_3 = 2\,475\,085\,119\,410\,944$ (`\eqref{eq:level10-moments}`). -/
theorem levelTenMoment_three : levelTenMoment 3 = 2475085119410944 := by
  have h := congrArg (fun x ↦ x.2.2.2.1) levelTenSummary_eq
  have hsym : LevelTree.dot (levelTenRecSeq 13)
      (LevelTree.applyK (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13)))) =
      LevelTree.dot (LevelTree.applyK (levelTenRecSeq 13))
        (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13))) :=
    (LevelTree.dot_applyK_symm (levelTenRecSeq 13)
      (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13)))).symm
  simpa only [levelTenSummary, levelTenMoment, hsym] using h

/-- Exact squared norm identity $\langle w, w \rangle = 16 d$ for
$w = 4v = (K_{10} + 4I) u_{13}$. -/
theorem levelTenCertVec_dot_self :
    LevelTree.dot levelTenCertVec levelTenCertVec = 16 * levelTenDenom := by
  have h0 := levelTenMoment_zero
  have h1 := levelTenMoment_one
  have h2 := levelTenMoment_two
  simp only [levelTenMoment] at h0 h1 h2
  have h1' :
      LevelTree.dot (LevelTree.applyK (levelTenRecSeq 13)) (levelTenRecSeq 13) =
        122512824426880 :=
    (LevelTree.dot_applyK_symm (levelTenRecSeq 13) (levelTenRecSeq 13)).trans h1
  dsimp only [levelTenCertVec]
  rw [LevelTree.dot_add_left, LevelTree.dot_add_right, LevelTree.dot_add_right,
    LevelTree.dot_smul_left, LevelTree.dot_smul_right, LevelTree.dot_smul_left,
    LevelTree.dot_smul_right, LevelTree.dot_applyK_symm]
  dsimp [levelTenDenom]
  linarith

/-- Exact quadratic form identity $\langle w, K_{10} w \rangle = 16 q$ for $w = 4v$. -/
theorem levelTenCertVec_dot_applyK :
    LevelTree.dot levelTenCertVec (LevelTree.applyK levelTenCertVec) =
      16 * levelTenNumer := by
  have h1 := levelTenMoment_one
  have h2 := levelTenMoment_two
  have h3 := levelTenMoment_three
  simp only [levelTenMoment] at h1 h2 h3
  have h1' :
      LevelTree.dot (LevelTree.applyK (levelTenRecSeq 13)) (levelTenRecSeq 13) =
        122512824426880 :=
    (LevelTree.dot_applyK_symm (levelTenRecSeq 13) (levelTenRecSeq 13)).trans h1
  have h2' : LevelTree.dot (LevelTree.applyK (levelTenRecSeq 13))
      (LevelTree.applyK (levelTenRecSeq 13)) = 590091378026240 :=
    (LevelTree.dot_applyK_symm (levelTenRecSeq 13)
      (LevelTree.applyK (levelTenRecSeq 13))).trans h2
  have h2'' : LevelTree.dot (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13)))
      (levelTenRecSeq 13) = 590091378026240 :=
    (LevelTree.dot_applyK_symm (LevelTree.applyK (levelTenRecSeq 13))
      (levelTenRecSeq 13)).trans h2'
  have h3' : LevelTree.dot (LevelTree.applyK (levelTenRecSeq 13))
      (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13))) = 2475085119410944 :=
    (LevelTree.dot_applyK_symm (levelTenRecSeq 13)
      (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13)))).trans h3
  have h3'' : LevelTree.dot (LevelTree.applyK (LevelTree.applyK (levelTenRecSeq 13)))
      (LevelTree.applyK (levelTenRecSeq 13)) = 2475085119410944 :=
    (LevelTree.dot_applyK_symm (LevelTree.applyK (levelTenRecSeq 13))
      (LevelTree.applyK (levelTenRecSeq 13))).trans h3'
  dsimp only [levelTenCertVec]
  rw [LevelTree.dot_add_left, LevelTree.dot_smul_left,
    ← LevelTree.dot_applyK_symm (LevelTree.applyK (levelTenRecSeq 13)),
    ← LevelTree.dot_applyK_symm (levelTenRecSeq 13),
    LevelTree.dot_add_right, LevelTree.dot_add_right,
    LevelTree.dot_smul_right, LevelTree.dot_smul_right]
  dsimp [levelTenNumer]
  linarith

/-- The certificate vector $w$ has zero coordinate sum ($w \in H_{10}$). -/
theorem levelTenCertVec_sum : levelTenCertVec.sum = 0 := by
  have hu := congrArg (fun x ↦ x.2.2.2.2.1) levelTenSummary_eq
  have hku := congrArg (fun x ↦ x.2.2.2.2.2) levelTenSummary_eq
  dsimp only [levelTenSummary] at hu hku
  dsimp only [levelTenCertVec]
  rw [LevelTree.sum_add, LevelTree.sum_smul]
  linarith

/-- Strict rational and algebraic threshold $\frac{q}{d} > \frac{179}{40} > 2\sqrt{5}$
(lines 1105–1112). -/
theorem levelTen_rayleigh_gt_two_sqrt_five :
    (179 : ℝ) / 40 < (levelTenNumer : ℝ) / (levelTenDenom : ℝ) ∧
      2 * Real.sqrt 5 < (179 : ℝ) / 40 := by
  refine ⟨?_, ?_⟩
  · dsimp [levelTenNumer, levelTenDenom]
    norm_num
  · have hsq : (2 * Real.sqrt 5) ^ 2 < ((179 : ℝ) / 40) ^ 2 := by
      calc
        (2 * Real.sqrt 5) ^ 2 = 4 * Real.sqrt 5 ^ 2 := by ring
        _ = 4 * 5 := by rw [Real.sq_sqrt (by norm_num)]
        _ < ((179 : ℝ) / 40) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 5]

/-- Exact level-10 eigenvalue certificate (`\ref{thm:aleshin-nonramanujan}`, lines 1028–1121):
$K_{10}$ has a nonzero mean-zero eigenvector $f \in H_{10}$ with real eigenvalue
$\lambda \ge \frac{572\,251\,333\,403\,184}{127\,833\,554\,901\,040} > \frac{179}{40} > 2\sqrt{5}$
and $\lambda \le 6$. -/
theorem aleshin_level_ten_eigenvalue :
    ∃ (μ : ℝ) (f : WordVec 10 → ℝ),
      f ≠ 0 ∧ (∑ w : WordVec 10, f w = 0) ∧
        aleshinAdj 10 *ᵥ f = μ • f ∧
        (levelTenNumer : ℝ) / (levelTenDenom : ℝ) ≤ μ ∧
        (179 : ℝ) / 40 < μ ∧
        2 * Real.sqrt 5 < μ ∧
        μ ≤ 6 := by
  classical
  let H : Submodule ℝ (EuclideanSpace ℝ (WordVec 10)) := meanZeroSubspace 10
  have hK_pres : ∀ g : EuclideanSpace ℝ (WordVec 10), g ∈ H →
      (WithLp.toLp 2 (aleshinAdj 10 *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec 10)) ∈ H := by
    intro g hg
    exact aleshinAdj_mem_meanZeroSubspace 10 g hg
  let TH : H →ₗ[ℝ] H :=
    { toFun := fun g ↦ ⟨WithLp.toLp 2 (aleshinAdj 10 *ᵥ g.1.ofLp), hK_pres g.1 g.2⟩
      map_add' := fun g₁ g₂ ↦ by
        ext w; simp [Matrix.mulVec_add]
      map_smul' := fun c g ↦ by
        ext w; simp [Matrix.mulVec_smul] }
  have hTH_symm : TH.IsSymmetric := by
    intro g₁ g₂
    change inner (𝕜 := ℝ)
        (WithLp.toLp 2 (aleshinAdj 10 *ᵥ g₁.1.ofLp) : EuclideanSpace ℝ (WordVec 10)) g₂.1 =
      inner (𝕜 := ℝ) g₁.1
        (WithLp.toLp 2 (aleshinAdj 10 *ᵥ g₂.1.ofLp) : EuclideanSpace ℝ (WordVec 10))
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(isSymm_aleshinAdj 10).apply i j]
    ring
  let b := hTH_symm.eigenvectorBasis rfl
  let μ := hTH_symm.eigenvalues rfl
  let wVec : EuclideanSpace ℝ (WordVec 10) :=
    WithLp.toLp 2 (fun u : WordVec 10 ↦ (levelTenCertVec.toVec u : ℝ))
  have hwVec_mem : wVec ∈ H := by
    rw [mem_meanZeroSubspace_iff]
    have hsum : (∑ u : WordVec 10, (levelTenCertVec.toVec u : ℝ)) =
        ((levelTenCertVec.sum : Int) : ℝ) := by
      rw [LevelTree.sum_eq_sum_toVec]
      push_cast
      rfl
    change ∑ u : WordVec 10, (levelTenCertVec.toVec u : ℝ) = 0
    rw [hsum, levelTenCertVec_sum, Int.cast_zero]
  let wH : H := ⟨wVec, hwVec_mem⟩
  have hnorm_wH : ‖wH‖ ^ 2 = 16 * (levelTenDenom : ℝ) := by
    change ‖wVec‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ u : WordVec 10, ‖wVec.ofLp u‖ ^ 2) =
        ((LevelTree.dot levelTenCertVec levelTenCertVec : Int) : ℝ) := by
      rw [LevelTree.dot_eq_sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [wVec, Real.norm_eq_abs, sq]
    rw [hsum, levelTenCertVec_dot_self]
    push_cast
    ring
  have hinner_wH : inner (𝕜 := ℝ) wH (TH wH) = 16 * (levelTenNumer : ℝ) := by
    change inner (𝕜 := ℝ) wVec (WithLp.toLp 2 (aleshinAdj 10 *ᵥ wVec.ofLp) :
      EuclideanSpace ℝ (WordVec 10)) = _
    rw [PiLp.inner_apply]
    have hsum : (∑ u : WordVec 10,
        inner (𝕜 := ℝ) (wVec.ofLp u) ((aleshinAdj 10 *ᵥ wVec.ofLp) u)) =
        ((LevelTree.dot levelTenCertVec (LevelTree.applyK levelTenCertVec) : Int) : ℝ) := by
      rw [LevelTree.dot_eq_sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hK := LevelTree.aleshinAdj_mulVec_toVec levelTenCertVec u
      simp only [RCLike.inner_apply, conj_trivial, wVec]
      rw [hK, mul_comm]
    rw [hsum, levelTenCertVec_dot_applyK]
    push_cast
    ring
  have hex_i : ∃ i : Fin (Module.finrank ℝ H),
      (levelTenNumer : ℝ) / (levelTenDenom : ℝ) ≤ μ i := by
    by_contra hall
    push Not at hall
    have hsum_sq : ∑ i : Fin (Module.finrank ℝ H), (b.repr wH i) ^ 2 =
        16 * (levelTenDenom : ℝ) := by
      have h1 : ‖b.repr wH‖ ^ 2 = ‖wH‖ ^ 2 := by rw [b.repr.norm_map]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      linarith [hnorm_wH]
    have hsum_eig : ∑ i : Fin (Module.finrank ℝ H), μ i * (b.repr wH i) ^ 2 =
        16 * (levelTenNumer : ℝ) := by
      have hrepr_TH : ∀ i : Fin (Module.finrank ℝ H),
          b.repr (TH wH) i = μ i * b.repr wH i := by
        intro i
        rw [b.repr_apply_apply, b.repr_apply_apply, ← hTH_symm,
          hTH_symm.apply_eigenvectorBasis rfl i, inner_smul_left, conj_trivial]
        rfl
      have hinner_repr : inner (𝕜 := ℝ) wH (TH wH) =
          inner (𝕜 := ℝ) (b.repr wH) (b.repr (TH wH)) :=
        (b.repr.inner_map_map wH (TH wH)).symm
      rw [hinner_repr, PiLp.inner_apply] at hinner_wH
      have hterm : ∑ i : Fin (Module.finrank ℝ H),
          inner (𝕜 := ℝ) (b.repr wH i) (b.repr (TH wH) i) =
          ∑ i : Fin (Module.finrank ℝ H), μ i * (b.repr wH i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrepr_TH i, RCLike.inner_apply, conj_trivial]
        ring
      linarith
    have hd_pos : (0 : ℝ) < 16 * (levelTenDenom : ℝ) := by
      dsimp [levelTenDenom]; norm_num
    have hex_pos : ∃ i : Fin (Module.finrank ℝ H), 0 < (b.repr wH i) ^ 2 := by
      by_contra hzero
      push Not at hzero
      have h0 : ∑ i : Fin (Module.finrank ℝ H), (b.repr wH i) ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hzero i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    let r : ℝ := (levelTenNumer : ℝ) / (levelTenDenom : ℝ)
    have hstrict_i₀ : μ i₀ * (b.repr wH i₀) ^ 2 < r * (b.repr wH i₀) ^ 2 :=
      mul_lt_mul_of_pos_right (hall i₀) hi₀
    have hle_all : ∀ i : Fin (Module.finrank ℝ H),
        μ i * (b.repr wH i) ^ 2 ≤ r * (b.repr wH i) ^ 2 := fun i ↦
      mul_le_mul_of_nonneg_right (le_of_lt (hall i)) (sq_nonneg _)
    have hsum_lt : ∑ i : Fin (Module.finrank ℝ H), μ i * (b.repr wH i) ^ 2 <
        ∑ i : Fin (Module.finrank ℝ H), r * (b.repr wH i) ^ 2 :=
      Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨i₀, Finset.mem_univ i₀, hstrict_i₀⟩
    rw [← Finset.mul_sum, hsum_sq] at hsum_lt
    have hr_mul : r * (16 * (levelTenDenom : ℝ)) = 16 * (levelTenNumer : ℝ) := by
      dsimp [r, levelTenDenom, levelTenNumer]
      norm_num
    linarith
  obtain ⟨i, hi⟩ := hex_i
  obtain ⟨h179, h2sqrt5⟩ := levelTen_rayleigh_gt_two_sqrt_five
  let f : WordVec 10 → ℝ := (b i).1.ofLp
  have hf_ne : f ≠ 0 := by
    intro h0
    have hb0 : b i = 0 := Subtype.ext (WithLp.ofLp_injective _ h0)
    have hnorm1 : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hb0, norm_zero] at hnorm1
    norm_num at hnorm1
  have hf_sum : ∑ w : WordVec 10, f w = 0 := (b i).2
  have heig : aleshinAdj 10 *ᵥ f = (μ i) • f := by
    have h1 := congrArg (fun z : H ↦ z.1.ofLp) (hTH_symm.apply_eigenvectorBasis rfl i)
    exact h1
  have hle6 : μ i ≤ 6 := by
    obtain ⟨v₀, hv₀⟩ := Finset.exists_max_image Finset.univ (fun u : WordVec 10 ↦ |f u|)
      ⟨List.Vector.replicate 10 0, Finset.mem_univ _⟩
    have hv₀_pos : 0 < |f v₀| := by
      by_contra hle
      have h0 : f = 0 := by
        ext u
        have hu : |f u| ≤ 0 := le_trans (hv₀.2 u (Finset.mem_univ u)) (not_lt.mp hle)
        exact abs_nonpos_iff.mp hu
      exact hf_ne h0
    have hrow : |(aleshinAdj 10 *ᵥ f) v₀| ≤ 6 * |f v₀| := by
      calc
        |(aleshinAdj 10 *ᵥ f) v₀| = |∑ u : WordVec 10, aleshinAdj 10 v₀ u * f u| := rfl
        _ ≤ ∑ u : WordVec 10, |aleshinAdj 10 v₀ u * f u| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : WordVec 10, aleshinAdj 10 v₀ u * |f u| := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (aleshinAdj_nonneg 10 v₀ u)]
        _ ≤ ∑ u : WordVec 10, aleshinAdj 10 v₀ u * |f v₀| := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hv₀.2 u (Finset.mem_univ u))
              (aleshinAdj_nonneg 10 v₀ u)
        _ = 6 * |f v₀| := by
            rw [← Finset.sum_mul, sum_aleshinAdj_row]
    rw [heig, Pi.smul_apply, smul_eq_mul, abs_mul] at hrow
    have habs6 : |μ i| ≤ 6 := le_of_mul_le_mul_right hrow hv₀_pos
    exact (abs_le.mp habs6).2
  exact ⟨μ i, f, hf_ne, hf_sum, heig, hi, lt_of_lt_of_le h179 hi,
    lt_trans h2sqrt5 (lt_of_lt_of_le h179 hi), hle6⟩

/-- Helper: on a connected $6$-regular Aleshin graph, no nonzero mean-zero vector has
eigenvalue $6$. -/
private theorem not_aleshinAdj_mulVec_eq_six_smul_of_connected {n : ℕ}
    (hconn : (aleshinGraph n).Connected) {f : WordVec n → ℝ}
    (hf_ne : f ≠ 0) (hf_sum : ∑ w : WordVec n, f w = 0)
    (heig : aleshinAdj n *ᵥ f = (6 : ℝ) • f) : False := by
  obtain ⟨v₀, hv₀⟩ := Finset.exists_max_image Finset.univ f
    ⟨List.Vector.replicate n 0, Finset.mem_univ _⟩
  have hconst_reach : ∀ u : WordVec n, (aleshinGraph n).Reachable v₀ u → f u = f v₀ := by
    intro u hreach
    rcases hreach.symm with ⟨p⟩
    induction p with
    | nil => rfl
    | @cons x y z hadj q ih =>
      have hyz : f y = f z := ih hv₀ ⟨q.reverse⟩
      have hpos : 0 < aleshinAdj n y x := hadj.2
      have h6 : ∑ w : WordVec n, aleshinAdj n y w * (f y - f w) = 0 := by
        have hy : (aleshinAdj n *ᵥ f) y = 6 * f y := congrFun heig y
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_aleshinAdj_row] at hy ⊢
        linarith
      have hnonneg : ∀ w ∈ (Finset.univ : Finset (WordVec n)),
          0 ≤ aleshinAdj n y w * (f y - f w) := fun w _ ↦
        mul_nonneg (aleshinAdj_nonneg n y w)
          (sub_nonneg.mpr (hyz.symm ▸ hv₀.2 w (Finset.mem_univ w)))
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h6 x (Finset.mem_univ x)
      rcases mul_eq_zero.mp hx0 with hA0 | hdiff0
      · linarith
      · linarith
  have hconst_all : ∀ u : WordVec n, f u = f v₀ := fun u ↦ hconst_reach u (hconn v₀ u)
  have hN_pos : (0 : ℝ) < (Fintype.card (WordVec n) : ℝ) := by
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨v₀⟩
  have hfv0 : f v₀ = 0 := by
    have hsum' : ∑ u : WordVec n, f v₀ = 0 := by
      simpa [hconst_all] using hf_sum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum'
    rcases mul_eq_zero.mp hsum' with hcard0 | h0
    · linarith
    · exact h0
  apply hf_ne
  ext u
  rw [hconst_all u, hfv0]
  rfl

/-- Theorem `\ref{thm:aleshin-nonramanujan}` (via Theorem `\ref{thm:expansion}`):
under `BellaterraRamanujanBound`, for every $n \ge 10$, the undirected Aleshin graph $A_n$ is
not Ramanujan, and its adjacency matrix $K_n$ has a nonconstant real eigenvalue $\lambda$ with
$\frac{572\,251\,333\,403\,184}{127\,833\,554\,901\,040} \le \lambda < 6$ (in particular,
$\lambda > \frac{179}{40} > 2\sqrt{5}$). -/
theorem aleshin_not_ramanujan_of_bellaterra (hBell : BellaterraRamanujanBound)
    {n : ℕ} (hn : 10 ≤ n) :
    ¬ IsRamanujanRegularMultigraph (aleshinGraph n) (aleshinAdj n) 6 ∧
      ∃ (μ : ℝ) (f : WordVec n → ℝ),
        f ≠ 0 ∧ (∑ w : WordVec n, f w = 0) ∧
          aleshinAdj n *ᵥ f = μ • f ∧
          (levelTenNumer : ℝ) / (levelTenDenom : ℝ) ≤ μ ∧
          (179 : ℝ) / 40 < μ ∧
          2 * Real.sqrt 5 < μ ∧
          μ < 6 := by
  obtain ⟨μ, f₁₀, hf₁₀_ne, hf₁₀_sum, heig₁₀, hq_le, h179_lt, h2sqrt5_lt, _⟩ :=
    aleshin_level_ten_eigenvalue
  obtain ⟨hf_ne, hf_sum, heig⟩ :=
    aleshinAdj_eigenvalue_persistence hn hf₁₀_ne hf₁₀_sum heig₁₀
  let f := levelPullback hn f₁₀
  obtain ⟨_, heigR, _, hconn, _, _⟩ := aleshin_spectral_expansion hBell (by omega : 1 ≤ n)
  let fC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun w ↦ (f w : ℂ))
  have hfC_mem : fC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ w : WordVec n, (f w : ℂ)) = ((∑ w : WordVec n, f w : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hf_sum, Complex.ofReal_zero]
  let g : meanZeroSubspaceComplex n := ⟨fC, hfC_mem⟩
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hf_ne
    ext w
    have hw := congrArg (fun z : meanZeroSubspaceComplex n ↦ (z.1.ofLp w).re) h0
    simpa [g, fC, f] using hw
  have hg_eig : aleshinAdjH n g = (μ : ℂ) • g := by
    ext w
    have h1 : (aleshinAdj n *ᵥ f) w = μ * f w := congrFun heig w
    change (matCLM (toComplexMat (aleshinAdj n)) fC).ofLp w = (μ : ℂ) * fC.ofLp w
    have h2 : (matCLM (toComplexMat (aleshinAdj n)) fC).ofLp w = ((aleshinAdj n *ᵥ f) w : ℂ) := by
      simp [matCLM_def, toComplexMat_def, fC, Matrix.mulVec, dotProduct]
    rw [h2, h1]
    simp [fC]
  have hμ_bound := heigR μ g hg_ne hg_eig
  have h4sqrt2_lt6 : 4 * Real.sqrt 2 < 6 := by
    have hsq : (4 * Real.sqrt 2) ^ 2 < 6 ^ 2 := by
      calc
        (4 * Real.sqrt 2) ^ 2 = 16 * Real.sqrt 2 ^ 2 := by ring
        _ = 16 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ < 6 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hμ_lt6 : μ < 6 := lt_of_le_of_lt (Set.mem_Icc.mp hμ_bound).2 h4sqrt2_lt6
  refine ⟨?_, μ, f, hf_ne, hf_sum, heig, hq_le, h179_lt, h2sqrt5_lt, hμ_lt6⟩
  rintro ⟨_, hspec⟩
  have habs := hspec μ f hf_ne heig (by norm_num; linarith) (by norm_num; linarith)
  have hsqrt5 : Real.sqrt (((6 : ℕ) : ℝ) - 1) = Real.sqrt 5 := by norm_num
  rw [hsqrt5] at habs
  have hle_abs : μ ≤ |μ| := le_abs_self μ
  linarith

/-- Theorem `\ref{thm:aleshin-nonramanujan}` (unconditional): for every $n \ge 10$, the
undirected Aleshin graph $A_n$ is not Ramanujan, and $K_n$ has a nonconstant real eigenvalue
$\lambda \ge \frac{572\,251\,333\,403\,184}{127\,833\,554\,901\,040} > \frac{179}{40} >
2\sqrt{5}$. -/
theorem aleshin_not_ramanujan {n : ℕ} (hn : 10 ≤ n) :
    ¬ IsRamanujanRegularMultigraph (aleshinGraph n) (aleshinAdj n) 6 ∧
      ∃ (μ : ℝ) (f : WordVec n → ℝ),
        f ≠ 0 ∧ (∑ w : WordVec n, f w = 0) ∧
          aleshinAdj n *ᵥ f = μ • f ∧
          (levelTenNumer : ℝ) / (levelTenDenom : ℝ) ≤ μ ∧
          (179 : ℝ) / 40 < μ ∧
          2 * Real.sqrt 5 < μ ∧
          μ ≤ 6 := by
  obtain ⟨μ, f₁₀, hf₁₀_ne, hf₁₀_sum, heig₁₀, hq_le, h179_lt, h2sqrt5_lt, hle6⟩ :=
    aleshin_level_ten_eigenvalue
  obtain ⟨hf_ne, hf_sum, heig⟩ :=
    aleshinAdj_eigenvalue_persistence hn hf₁₀_ne hf₁₀_sum heig₁₀
  let f := levelPullback hn f₁₀
  refine ⟨?_, μ, f, hf_ne, hf_sum, heig, hq_le, h179_lt, h2sqrt5_lt, hle6⟩
  rintro ⟨hconn, hspec⟩
  have hne6 : μ ≠ 6 := fun h6 ↦
    not_aleshinAdj_mulVec_eq_six_smul_of_connected hconn hf_ne hf_sum (h6 ▸ heig)
  have habs := hspec μ f hf_ne heig (by norm_num; exact hne6) (by norm_num; linarith)
  have hsqrt5 : Real.sqrt (((6 : ℕ) : ℝ) - 1) = Real.sqrt 5 := by norm_num
  rw [hsqrt5] at habs
  have hle_abs : μ ≤ |μ| := le_abs_self μ
  linarith

end LevelTenCertificate

end Papers.arxiv_2610_30662

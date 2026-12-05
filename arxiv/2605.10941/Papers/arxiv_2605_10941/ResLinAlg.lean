module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.RandomGraph
public import Papers.arxiv_2605_10941.ResLinSafe
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 1): `NonEdge_M`, Affine Substitutions, and Algorithm 3 Invariants

This module formalizes the definitions, Algorithm 3 (random-walk parity decision tree simulator),
and distributional invariants of Section 5.2 of *Average-Case Hardness of Binary-Encoded Clique in
Proof and Communication Complexity* (`sec-binCliqueResLin.tex:98-225`):

* `NonEdge_M^G` (`nonEdgeSearch`) and reduction from `clauseSearchZMod2 (bCliqueBlockCNF G)`
  (`exists_affineDAG_nonEdge_empty`).
* Block-respecting affine substitutions (`AffineSub`), parity decision trees (`PDT`), and
  depth-truncated DAG expansion (`AffineDAG.truncateToPDT`).
* Algorithm 3 (`alg3Step`, `alg3Run`), **Lemma 5.8 (`lemma_simulation_properties`,
  Byramji–Impagliazzo 2025 Lemma 4.1)**, and **Lemma 5.9 (`alg3Run_bind_condOutputDist`,
  `lemma_PDTwalkRelation_le`, `lemma_PDTwalkRelation_eq`, Byramji–Impagliazzo 2025 Lemma 4.2)**.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators

/-! ### Helper: Bernoulli Inequality -/

/-- Bernoulli's inequality for `a ≤ 1`: `1 - n * a ≤ (1 - a) ^ n`. -/
theorem bernoulli_one_sub_le_pow {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1a : 0 ≤ 1 - a := by linarith
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hquad : 0 ≤ (n : ℝ) * a ^ 2 := by positivity
    nlinarith

/-! ### Remaining Blocks, Block-Cliques, and `NonEdge_M` -/

section NonEdgeProblem

/-- Blocks outside `blockOfSet M`. -/
abbrev RemBlock {k b : ℕ} (M : Finset (Fin k × (Fin b → Bool))) : Type :=
  {i : Fin k // i ∉ blockOfSet M}

/-- Variables in the remaining blocks `[k] \ B(M)`. -/
abbrev RemVar {k b : ℕ} (M : Finset (Fin k × (Fin b → Bool))) : Type :=
  RemBlock M × Fin b

/-- A vertex set `M` is a *block-clique* in `G` if any two vertices in `M` from distinct blocks
are adjacent in `G` (`sec-binCliqueResLin.tex:101`). -/
@[expose] def IsBlockClique {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (M : Finset (Fin k × (Fin b → Bool))) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, u.1 ≠ v.1 → G.Adj u v

theorem isBlockClique_empty {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool))) :
    IsBlockClique G ∅ := by
  intro u hu; exact absurd hu (Finset.notMem_empty u)

/-- Common neighborhood `N^∩(M, i)` viewed as a `Finset (Fin b → ZMod 2)`. -/
def remCommonNeighbors {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (M : Finset (Fin k × (Fin b → Bool))) (i : RemBlock M) : Finset (Fin b → ZMod 2) :=
  (commonNeighborhood G M i.1).image boolToZMod2

theorem boolToZMod2_injective {V : Type*} : Function.Injective (boolToZMod2 (V := V)) :=
  (boolZMod2Equiv V).injective

theorem zMod2ToBool_boolToZMod2 {V : Type*} (u : V → Bool) :
    zMod2ToBool (boolToZMod2 u) = u :=
  (boolZMod2Equiv V).left_inv u

theorem boolToZMod2_zMod2ToBool {V : Type*} (x : V → ZMod 2) :
    boolToZMod2 (zMod2ToBool x) = x :=
  (boolZMod2Equiv V).right_inv x

theorem mem_remCommonNeighbors_iff {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {M : Finset (Fin k × (Fin b → Bool))} {i : RemBlock M} {y : Fin b → ZMod 2} :
    y ∈ remCommonNeighbors G M i ↔ zMod2ToBool y ∈ commonNeighborhood G M i.1 := by
  simp only [remCommonNeighbors, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [zMod2ToBool_boolToZMod2]
  · intro h
    exact ⟨zMod2ToBool y, h, boolToZMod2_zMod2ToBool y⟩

theorem card_remCommonNeighbors {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (M : Finset (Fin k × (Fin b → Bool))) (i : RemBlock M) :
    (remCommonNeighbors G M i).card = (commonNeighborhood G M i.1).card :=
  Finset.card_image_of_injective _ boolToZMod2_injective

/-- Under `(α, β, R)`-bounded common neighborhoods with `β < 1/300` and `100 R (1 - α) ≤ 1`,
every vertex set `S` of size `≤ R` has `α ^ |S| ≥ 99/100` and `|N^∩(S, i)| > (2/3) * 2^b`. -/
theorem commonNeighborhood_card_gt_two_thirds {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} {α β : ℝ} {R : ℕ}
    (hG : HasBoundedCommonNeighbors G α β (R : ℝ))
    (hα1 : α ≤ 1) (hβ : β < 1 / 300) (hRα : (R : ℝ) * (100 * (1 - α)) ≤ 1)
    {S : Finset (Fin k × (Fin b → Bool))} (hS : S.card ≤ R) {i : Fin k} (hi : i ∉ blockOfSet S) :
    2 * 2 ^ b < 3 * (commonNeighborhood G S i).card := by
  have h1α_nn : 0 ≤ 1 - α := by linarith
  have hR_le : (S.card : ℝ) * (1 - α) ≤ 1 / 100 := by
    have hSR : (S.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hS
    nlinarith
  have hα_pow : (99 / 100 : ℝ) ≤ α ^ S.card := by
    by_cases hS0 : S.card = 0
    · rw [hS0, pow_zero]; norm_num
    · have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      have hle1 : 1 - α ≤ 1 := by nlinarith
      have hbern := bernoulli_one_sub_le_pow hle1 S.card
      have heq : 1 - (1 - α) = α := by ring
      rw [heq] at hbern
      linarith
  have hge := hG.card_ge (by exact_mod_cast hS) hi
  have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hprod : (2 / 3 : ℝ) * (2 ^ b : ℝ) < (1 - β) * (α ^ S.card * (2 ^ b : ℝ)) := by
    have h1 : (2 / 3 : ℝ) < (1 - β) * α ^ S.card := by nlinarith
    nlinarith
  have hlt : (2 : ℝ) * (2 ^ b : ℝ) < 3 * ((commonNeighborhood G S i).card : ℝ) := by linarith
  exact_mod_cast hlt

/-- Total search problem `NonEdge_M^G` (`sec-binCliqueResLin.tex:101`). -/
@[expose] def nonEdgeSearch {k b : ℕ} (G : SimpleGraph (Fin k × (Fin b → Bool)))
    (M : Finset (Fin k × (Fin b → Bool)))
    (hunsat : ¬ (bCliqueBlockCNF G).Satisfiable) (hM : IsBlockClique G M) :
    TotalSearchProblem (RemVar M → ZMod 2) (RemBlock M × RemBlock M) where
  rel x o :=
    (∀ i : RemBlock M, zMod2ToBool (fun a ↦ x (i, a)) ∈ commonNeighborhood G M i.1) →
      o.1 ≠ o.2 ∧
      ¬ G.Adj (o.1.1, zMod2ToBool (fun a ↦ x (o.1, a)))
              (o.2.1, zMod2ToBool (fun a ↦ x (o.2, a)))
  total x := by
    classical
    by_cases hval : ∀ i : RemBlock M,
        zMod2ToBool (fun a ↦ x (i, a)) ∈ commonNeighborhood G M i.1
    · by_contra hno
      push Not at hno
      let pick : Fin k → (Fin b → Bool) := fun i ↦
        if hi : i ∈ blockOfSet M then
          (Finset.mem_image.1 hi).choose.2
        else
          zMod2ToBool (fun a ↦ x (⟨i, hi⟩, a))
      have hpick_mem : ∀ (i : Fin k) (hi : i ∈ blockOfSet M), (i, pick i) ∈ M := by
        intro i hi
        have hspec := (Finset.mem_image.1 hi).choose_spec
        have h2 : (i, pick i) = (Finset.mem_image.1 hi).choose :=
          Prod.ext hspec.2.symm (by simp [pick, hi])
        rw [h2]
        exact hspec.1
      have hclique : ∀ i j : Fin k, i ≠ j → G.Adj (i, pick i) (j, pick j) := by
        intro i j hij
        by_cases hi : i ∈ blockOfSet M
        · by_cases hj : j ∈ blockOfSet M
          · exact hM _ (hpick_mem i hi) _ (hpick_mem j hj) hij
          · have hnb := hval ⟨j, hj⟩
            have hpickj : pick j = zMod2ToBool (fun a ↦ x (⟨j, hj⟩, a)) := by simp [pick, hj]
            rw [hpickj]
            exact (mem_commonNeighborhood.1 hnb) _ (hpick_mem i hi)
        · by_cases hj : j ∈ blockOfSet M
          · have hnb := hval ⟨i, hi⟩
            have hpicki : pick i = zMod2ToBool (fun a ↦ x (⟨i, hi⟩, a)) := by simp [pick, hi]
            rw [hpicki]
            exact (G.adj_comm _ _).1 ((mem_commonNeighborhood.1 hnb) _ (hpick_mem j hj))
          · have hne : (⟨i, hi⟩ : RemBlock M) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
            have hpicki : pick i = zMod2ToBool (fun a ↦ x (⟨i, hi⟩, a)) := by simp [pick, hi]
            have hpickj : pick j = zMod2ToBool (fun a ↦ x (⟨j, hj⟩, a)) := by simp [pick, hj]
            rw [hpicki, hpickj]
            exact (hno (⟨i, hi⟩, ⟨j, hj⟩)).2 hne
      apply hunsat
      refine ⟨fun p ↦ pick p.1 p.2, (bCliqueBlockCNF_eval_true_iff G _).2 fun i j hij ↦ ?_⟩
      exact hclique i j hij
    · by_cases hne : Nonempty (RemBlock M)
      · exact ⟨(Classical.arbitrary _, Classical.arbitrary _), fun h ↦ absurd h hval⟩
      · exfalso
        have hall : ∀ i : Fin k, i ∈ blockOfSet M := by
          intro i; by_contra hi; exact hne ⟨⟨i, hi⟩⟩
        let pick : Fin k → (Fin b → Bool) := fun i ↦ (Finset.mem_image.1 (hall i)).choose.2
        apply hunsat
        refine ⟨fun p ↦ pick p.1 p.2, (bCliqueBlockCNF_eval_true_iff G _).2 fun i j hij ↦ ?_⟩
        have hmem : ∀ r : Fin k, (r, pick r) ∈ M := by
          intro r
          have hspec := (Finset.mem_image.1 (hall r)).choose_spec
          have h2 : (r, pick r) = (Finset.mem_image.1 (hall r)).choose :=
            Prod.ext hspec.2.symm rfl
          rw [h2]; exact hspec.1
        exact hM _ (hmem i) _ (hmem j) hij

theorem mem_nonEdgeSearch_preimage_iff {k b : ℕ} {G : SimpleGraph (Fin k × (Fin b → Bool))}
    {M : Finset (Fin k × (Fin b → Bool))} {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    {hM : IsBlockClique G M} {o : RemBlock M × RemBlock M} {x : RemVar M → ZMod 2} :
    x ∈ (nonEdgeSearch G M hunsat hM).preimage o ↔
      ((∀ i : RemBlock M, zMod2ToBool (fun a ↦ x (i, a)) ∈ commonNeighborhood G M i.1) →
        o.1 ≠ o.2 ∧
        ¬ G.Adj (o.1.1, zMod2ToBool (fun a ↦ x (o.1, a)))
                (o.2.1, zMod2ToBool (fun a ↦ x (o.2, a)))) := by rfl

/-- Convert an `AffineDAG` solving `clauseSearchZMod2 (bCliqueBlockCNF G) hunsat` into an
`AffineDAG` solving `nonEdgeSearch G ∅ hunsat (isBlockClique_empty G)` of identical size and
depth (`sec-binCliqueResLin.tex:102`). -/
theorem exists_affineDAG_nonEdge_empty {k b : ℕ}
    {G : SimpleGraph (Fin k × (Fin b → Bool))} {hunsat : ¬ (bCliqueBlockCNF G).Satisfiable}
    (D : AffineDAG (clauseSearchZMod2 (bCliqueBlockCNF G) hunsat)) :
    ∃ D' : AffineDAG (nonEdgeSearch G ∅ hunsat (isBlockClique_empty G)),
      D'.size = D.size ∧ D'.depth = D.depth := by
  let eBlock : RemBlock (k := k) (b := b) ∅ ≃ Fin k :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eVar : RemVar (k := k) (b := b) ∅ ≃ BlockVar k b := Equiv.prodCongr eBlock (Equiv.refl _)
  let mapForm : LinearForm (BlockVar k b) → LinearForm (RemVar (k := k) (b := b) ∅) :=
    fun f p ↦ f (eVar p)
  let mapAssign : (RemVar (k := k) (b := b) ∅ → ZMod 2) → (BlockVar k b → ZMod 2) :=
    fun x p ↦ x (eVar.symm p)
  have heval : ∀ (f : LinearForm (BlockVar k b)) (x : RemVar (k := k) (b := b) ∅ → ZMod 2),
      (mapForm f).eval x = f.eval (mapAssign x) := by
    intro f x
    rw [LinearForm.eval_eq_sum, LinearForm.eval_eq_sum]
    refine Fintype.sum_equiv eVar _ _ fun p ↦ ?_
    simp [mapForm, mapAssign]
  let mapSys : LinearSystem (BlockVar k b) → LinearSystem (RemVar (k := k) (b := b) ∅) :=
    fun Ψ ↦ Ψ.map fun eq ↦ (mapForm eq.1, eq.2)
  have hsys : ∀ (Ψ : LinearSystem (BlockVar k b)) (x : RemVar (k := k) (b := b) ∅ → ZMod 2),
      (mapSys Ψ).Holds x ↔ Ψ.Holds (mapAssign x) := by
    intro Ψ x
    simp only [LinearSystem.holds_iff, mapSys, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, heval]
  refine ⟨{
    size := D.size
    root := D.root
    depth := D.depth
    sys := fun v ↦ mapSys (D.sys v)
    nodeDepth := D.nodeDepth
    nodeDepth_le := D.nodeDepth_le
    branch := fun v ↦ (D.branch v).map fun t ↦ (mapForm t.1, t.2.1, t.2.2)
    branch_depth := fun v P u w hbr ↦ by
      cases h : D.branch v with
      | none => simp [h] at hbr
      | some t =>
        simp only [h, Option.map_some, Option.some.injEq] at hbr
        rcases Prod.mk.inj hbr with ⟨_, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact D.branch_depth v t.1 t.2.1 t.2.2 h
    root_sys := by simp [mapSys, D.root_sys]
    branch_sound := fun v P u w hbr ↦ by
      cases h : D.branch v with
      | none => simp [h] at hbr
      | some t =>
        simp only [h, Option.map_some, Option.some.injEq] at hbr
        rcases Prod.mk.inj hbr with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hsd := D.branch_sound v t.1 t.2.1 t.2.2 h
        constructor
        · intro x hx hP0
          rw [hsys] at hx ⊢
          rw [heval] at hP0
          exact hsd.1 (mapAssign x) hx hP0
        · intro x hx hP1
          rw [hsys] at hx ⊢
          rw [heval] at hP1
          exact hsd.2 (mapAssign x) hx hP1
    leaf_sound := fun v hbr ↦ by
      have hnone : D.branch v = none := by
        cases h : D.branch v with
        | none => rfl
        | some _ => simp [h] at hbr
      obtain ⟨cIdx, hc⟩ := D.leaf_sound v hnone
      have hmem := List.get_mem (bCliqueBlockCNF G) cIdx
      obtain ⟨i, j, u, w, hij, hna, hceq⟩ := (mem_bCliqueBlockCNF_iff G _).1 hmem
      refine ⟨(eBlock.symm i, eBlock.symm j), fun x hx ↦ ?_⟩
      rw [mem_nonEdgeSearch_preimage_iff]
      intro _
      have hax : (D.sys v).Holds (mapAssign x) := (hsys _ x).1 hx
      have hfalse : ((bCliqueBlockCNF G).get cIdx).eval (zMod2ToBool (mapAssign x)) = false :=
        (mem_clauseSearchZMod2_preimage_iff _ hunsat cIdx (mapAssign x)).1 (hc hax)
      rw [hceq] at hfalse
      have heq := (blockEdgeClause_eval_false_iff (zMod2ToBool (mapAssign x)) i j u w).1 hfalse
      refine ⟨fun h ↦ hij (congrArg Subtype.val h), ?_⟩
      have hu : zMod2ToBool (fun a ↦ x (eBlock.symm i, a)) = u := by
        funext a; exact heq.1 a
      have hw : zMod2ToBool (fun a ↦ x (eBlock.symm j, a)) = w := by
        funext a; exact heq.2 a
      change ¬ G.Adj (i, zMod2ToBool (fun a ↦ x (eBlock.symm i, a)))
        (j, zMod2ToBool (fun a ↦ x (eBlock.symm j, a)))
      rw [hu, hw]
      exact hna
  }, rfl, rfl⟩

end NonEdgeProblem

/-! ### Block-Respecting Affine Substitutions and Parity Decision Trees -/

section AffineSubAndPDT

/-- A block-respecting affine substitution `ρ` on `ι × α` with free block set `free`. -/
structure AffineSub (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] where
  /-- Set of unassigned (free) blocks. -/
  free : Finset ι
  /-- Constant shift of each variable. -/
  const : ι × α → ZMod 2
  /-- Linear dependence matrix. -/
  coeff : ι × α → ι × α → ZMod 2
  /-- Free variables map to themselves: `const p = 0` for `p.1 ∈ free`. -/
  const_free : ∀ p, p.1 ∈ free → const p = 0
  /-- Free variables have identity rows. -/
  coeff_free : ∀ p q, p.1 ∈ free → coeff p q = if q = p then 1 else 0
  /-- Every row depends only on variables in `free`. -/
  coeff_support : ∀ p q, q.1 ∉ free → coeff p q = 0

/-- Identity affine substitution with all blocks free. -/
def AffineSub.id (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] :
    AffineSub ι α where
  free := Finset.univ
  const := fun _ ↦ 0
  coeff := fun p q ↦ if q = p then 1 else 0
  const_free := fun _ _ ↦ rfl
  coeff_free := fun _ _ _ ↦ rfl
  coeff_support := fun _ q hq ↦ absurd (Finset.mem_univ q.1) hq

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- Evaluate an affine substitution `ρ` on an assignment `z : ι × α → ZMod 2`. -/
def AffineSub.eval (ρ : AffineSub ι α) (z : ι × α → ZMod 2) (p : ι × α) : ZMod 2 :=
  ρ.const p + ∑ q : ι × α, ρ.coeff p q * z q

theorem AffineSub.eval_free (ρ : AffineSub ι α) (z : ι × α → ZMod 2) {p : ι × α}
    (hp : p.1 ∈ ρ.free) : ρ.eval z p = z p := by
  simp [AffineSub.eval, ρ.const_free p hp, ρ.coeff_free p _ hp]

theorem AffineSub.eval_congr_free (ρ : AffineSub ι α) {z₁ z₂ : ι × α → ZMod 2}
    (h : ∀ p, p.1 ∈ ρ.free → z₁ p = z₂ p) : ρ.eval z₁ = ρ.eval z₂ := by
  funext p
  simp only [AffineSub.eval]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q.1 ∈ ρ.free
  · rw [h q hq]
  · simp [ρ.coeff_support p q hq]

@[simp]
theorem AffineSub.eval_id (z : ι × α → ZMod 2) : (AffineSub.id ι α).eval z = z := by
  funext p
  exact (AffineSub.id ι α).eval_free z (Finset.mem_univ p.1)

/-- Substitute `ρ` into a linear form `P'`, returning `(P_rem, c_rem)` such that
`P'.eval (ρ.eval z) = P_rem.eval z + c_rem` and `P_rem` is supported inside `ρ.free`. -/
def AffineSub.substForm (ρ : AffineSub ι α) (P' : LinearForm (ι × α)) :
    LinearForm (ι × α) × ZMod 2 :=
  (fun q ↦ ∑ p : ι × α, P' p * ρ.coeff p q, ∑ p : ι × α, P' p * ρ.const p)

theorem AffineSub.substForm_eval (ρ : AffineSub ι α) (P' : LinearForm (ι × α))
    (z : ι × α → ZMod 2) :
    P'.eval (ρ.eval z) = (ρ.substForm P').1.eval z + (ρ.substForm P').2 := by
  simp only [LinearForm.eval_eq_sum, AffineSub.eval, AffineSub.substForm, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

theorem AffineSub.substForm_support (ρ : AffineSub ι α) (P' : LinearForm (ι × α))
    {q : ι × α} (hq : q.1 ∉ ρ.free) : (ρ.substForm P').1 q = 0 := by
  simp [AffineSub.substForm, ρ.coeff_support _ q hq]

/-- Compose `ρ` with an elementary substitution fixing block `i₀ ∈ ρ.free`. -/
def AffineSub.fixBlock (ρ : AffineSub ι α) (i₀ : ι) (_hi₀ : i₀ ∈ ρ.free)
    (j₀ : α) (c_j₀ : ZMod 2) (y_other : α → ZMod 2) (row_j₀ : ι × α → ZMod 2)
    (_hrow : ∀ q, q.1 ∉ ρ.free.erase i₀ → row_j₀ q = 0) : AffineSub ι α where
  free := ρ.free.erase i₀
  const p := ρ.const p + ρ.coeff p (i₀, j₀) * c_j₀ +
    ∑ a ∈ Finset.univ.erase j₀, ρ.coeff p (i₀, a) * y_other a
  coeff p q := if q.1 ∈ ρ.free.erase i₀ then ρ.coeff p q + ρ.coeff p (i₀, j₀) * row_j₀ q else 0
  const_free p hp := by
    have hpi : p.1 ≠ i₀ := (Finset.mem_erase.1 hp).1
    have hpF : p.1 ∈ ρ.free := (Finset.mem_erase.1 hp).2
    have hne1 : (i₀, j₀) ≠ p := fun h ↦ hpi (congrArg Prod.fst h).symm
    have hsum : ∑ a ∈ Finset.univ.erase j₀, ρ.coeff p (i₀, a) * y_other a = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hnea : (i₀, a) ≠ p := fun h ↦ hpi (congrArg Prod.fst h).symm
      simp [ρ.coeff_free p _ hpF, hnea]
    rw [ρ.const_free p hpF, ρ.coeff_free p _ hpF, hsum]
    simp [hne1]
  coeff_free p q hp := by
    have hpi : p.1 ≠ i₀ := (Finset.mem_erase.1 hp).1
    have hpF : p.1 ∈ ρ.free := (Finset.mem_erase.1 hp).2
    have hne1 : (i₀, j₀) ≠ p := fun h ↦ hpi (congrArg Prod.fst h).symm
    by_cases hq : q.1 ∈ ρ.free.erase i₀
    · simp [hq, ρ.coeff_free p _ hpF, hne1]
    · have hqp : q ≠ p := fun h ↦ hq (h ▸ hp)
      simp [hq, hqp]
  coeff_support p q hq := by simp [hq]

/-- Semantics of `AffineSub.fixBlock`. -/
theorem AffineSub.eval_fixBlock (ρ : AffineSub ι α) (i₀ : ι) (hi₀ : i₀ ∈ ρ.free)
    (j₀ : α) (c_j₀ : ZMod 2) (y_other : α → ZMod 2) (row_j₀ : ι × α → ZMod 2)
    (hrow : ∀ q, q.1 ∉ ρ.free.erase i₀ → row_j₀ q = 0) (z : ι × α → ZMod 2) :
    (ρ.fixBlock i₀ hi₀ j₀ c_j₀ y_other row_j₀ hrow).eval z =
      ρ.eval (fun q ↦
        if q.1 = i₀ then
          if q.2 = j₀ then c_j₀ + ∑ r : ι × α, row_j₀ r * z r else y_other q.2
        else z q) := by
  let z' : ι × α → ZMod 2 := fun q ↦
    if q.1 = i₀ then
      if q.2 = j₀ then c_j₀ + ∑ r : ι × α, row_j₀ r * z r else y_other q.2
    else z q
  funext p
  simp only [AffineSub.eval, AffineSub.fixBlock]
  have hsum_z' : ∑ q : ι × α, ρ.coeff p q * z' q =
      (∑ q ∈ Finset.univ.filter (fun q : ι × α ↦ q.1 ∈ ρ.free.erase i₀), ρ.coeff p q * z q) +
      ρ.coeff p (i₀, j₀) * (c_j₀ + ∑ r : ι × α, row_j₀ r * z r) +
      ∑ a ∈ Finset.univ.erase j₀, ρ.coeff p (i₀, a) * y_other a := by
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hblk_i₀ : ∑ a : α, ρ.coeff p (i₀, a) * z' (i₀, a) =
        ρ.coeff p (i₀, j₀) * (c_j₀ + ∑ r : ι × α, row_j₀ r * z r) +
        ∑ a ∈ Finset.univ.erase j₀, ρ.coeff p (i₀, a) * y_other a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      · simp [z']
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne : a ≠ j₀ := (Finset.mem_erase.1 ha).1
        simp [z', hne]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ a : α, ρ.coeff p (i, a) * z' (i, a) =
        ∑ q ∈ Finset.univ.filter (fun q : ι × α ↦ q.1 ∈ ρ.free.erase i₀), ρ.coeff p q * z q := by
      rw [Finset.sum_filter, Fintype.sum_prod_type,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : ∑ a : α, (if i₀ ∈ ρ.free.erase i₀ then ρ.coeff p (i₀, a) * z (i₀, a) else 0) =
          0 := by simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
      by_cases hiF : i ∈ ρ.free
      · simp [z', hne, hiF]
      · simp [hne, hiF, ρ.coeff_support p (i, a) hiF]
    rw [hblk_i₀, hrest]
    ring
  have hsum_lhs : ∑ q : ι × α,
      (if q.1 ∈ ρ.free.erase i₀ then ρ.coeff p q + ρ.coeff p (i₀, j₀) * row_j₀ q else 0) * z q =
      (∑ q ∈ Finset.univ.filter (fun q : ι × α ↦ q.1 ∈ ρ.free.erase i₀), ρ.coeff p q * z q) +
      ρ.coeff p (i₀, j₀) * ∑ r : ι × α, row_j₀ r * z r := by
    have hsplit : ∑ q : ι × α,
        (if q.1 ∈ ρ.free.erase i₀ then ρ.coeff p q + ρ.coeff p (i₀, j₀) * row_j₀ q else 0) * z q =
        (∑ q : ι × α, if q.1 ∈ ρ.free.erase i₀ then ρ.coeff p q * z q else 0) +
        ∑ q : ι × α, if q.1 ∈ ρ.free.erase i₀ then
          ρ.coeff p (i₀, j₀) * (row_j₀ q * z q) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q.1 ∈ ρ.free.erase i₀
      · simp [hq]; ring
      · simp [hq]
    rw [hsplit, ← Finset.sum_filter]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q.1 ∈ ρ.free.erase i₀
    · simp [hq]
    · simp [hq, hrow q hq]
  rw [hsum_z', hsum_lhs]
  ring

/-- A parity decision tree over variables `V` with leaf outputs in `O`. -/
inductive PDT (V O : Type*) where
  /-- Leaf outputting `o`. -/
  | leaf (o : O)
  /-- Internal node querying linear form `P`, branching `left` on `P = 0` and `right` on `P = 1`. -/
  | node (P : LinearForm V) (left right : PDT V O)

/-- Depth (maximum root-to-leaf path length) of a `PDT`. -/
@[expose] def PDT.depth {V O : Type*} : PDT V O → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

/-- Depth of a leaf `PDT` is `0`. -/
@[simp] theorem PDT.depth_leaf {V O : Type*} (o : O) : (PDT.leaf o : PDT V O).depth = 0 := rfl

/-- Depth of an internal node `PDT`. -/
@[simp] theorem PDT.depth_node {V O : Type*} (P : LinearForm V) (l r : PDT V O) :
    (PDT.node P l r).depth = max l.depth r.depth + 1 := rfl

/-- Evaluate a `PDT` on an assignment `x : V → ZMod 2`. -/
@[expose] def PDT.eval {V O : Type*} [Fintype V] (x : V → ZMod 2) : PDT V O → O
  | .leaf o => o
  | .node P l r => if P.eval x = 0 then l.eval x else r.eval x

/-- Evaluation of a leaf `PDT`. -/
@[simp] theorem PDT.eval_leaf {V O : Type*} [Fintype V] (x : V → ZMod 2) (o : O) :
    (PDT.leaf o : PDT V O).eval x = o := rfl

/-- Evaluation of an internal node `PDT`. -/
theorem PDT.eval_node {V O : Type*} [Fintype V] (x : V → ZMod 2) (P : LinearForm V)
    (l r : PDT V O) :
    (PDT.node P l r).eval x = if P.eval x = 0 then l.eval x else r.eval x := rfl

/-- Expand an `AffineDAG` from node `v` into a `PDT` truncated at depth `d`, labeling every leaf
by the corresponding DAG node `Fin D.size`. -/
def AffineDAG.truncateToPDT {V O : Type*} [Fintype V] {S : TotalSearchProblem (V → ZMod 2) O}
    (D : AffineDAG S) : ℕ → Fin D.size → PDT V (Fin D.size)
  | 0, v => .leaf v
  | d + 1, v =>
    match D.branch v with
    | none => .leaf v
    | some (P, u, w) => .node P (D.truncateToPDT d u) (D.truncateToPDT d w)

theorem AffineDAG.truncateToPDT_depth_le {V O : Type*} [Fintype V]
    {S : TotalSearchProblem (V → ZMod 2) O} (D : AffineDAG S) (d : ℕ) (v : Fin D.size) :
    (D.truncateToPDT d v).depth ≤ d := by
  induction d generalizing v with
  | zero => simp [truncateToPDT]
  | succ d ih =>
    simp only [truncateToPDT]
    cases D.branch v with
    | none => simp
    | some t =>
      exact Nat.succ_le_succ (max_le (ih t.2.1) (ih t.2.2))

theorem AffineDAG.truncateToPDT_eval_holds {V O : Type*} [Fintype V]
    {S : TotalSearchProblem (V → ZMod 2) O} (D : AffineDAG S) (d : ℕ) (v : Fin D.size)
    (x : V → ZMod 2) (hv : (D.sys v).Holds x) :
    (D.sys ((D.truncateToPDT d v).eval x)).Holds x ∧
    (D.branch ((D.truncateToPDT d v).eval x) = none ∨
      D.nodeDepth ((D.truncateToPDT d v).eval x) + d ≤ D.nodeDepth v) := by
  induction d generalizing v with
  | zero =>
    simp only [truncateToPDT, PDT.eval, add_zero]
    exact ⟨hv, Or.inr le_rfl⟩
  | succ d ih =>
    simp only [truncateToPDT]
    cases hbr : D.branch v with
    | none =>
      simp only [PDT.eval]
      exact ⟨hv, Or.inl hbr⟩
    | some t =>
      simp only [PDT.eval]
      have hsd := D.branch_sound v t.1 t.2.1 t.2.2 hbr
      have hdp := D.branch_depth v t.1 t.2.1 t.2.2 hbr
      by_cases hP : t.1.eval x = 0
      · simp only [hP, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih t.2.1 (hsd.1 x hv hP)
        refine ⟨h1, h2.imp_right fun hd ↦ ?_⟩
        exact Nat.le_trans (by omega : D.nodeDepth ((D.truncateToPDT d t.2.1).eval x) + (d + 1) ≤
          D.nodeDepth t.2.1 + 1) (Nat.succ_le_of_lt hdp.1)
      · have hP1 : t.1.eval x = 1 := by
          have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact (h2 _).resolve_left hP
        simp only [hP, ↓reduceIte]
        obtain ⟨h1, h2⟩ := ih t.2.2 (hsd.2 x hv hP1)
        refine ⟨h1, h2.imp_right fun hd ↦ ?_⟩
        exact Nat.le_trans (by omega : D.nodeDepth ((D.truncateToPDT d t.2.2).eval x) + (d + 1) ≤
          D.nodeDepth t.2.2 + 1) (Nat.succ_le_of_lt hdp.2)

end AffineSubAndPDT

/-! ### Bit Flipping on `α → ZMod 2` -/

section FlipBit

variable {α : Type*} [DecidableEq α]

/-- Flip bit `j` of a vector `y : α → ZMod 2`. -/
def flipBit (y : α → ZMod 2) (j : α) : α → ZMod 2 :=
  fun a ↦ if a = j then y a + 1 else y a

@[simp]
theorem flipBit_flipBit (y : α → ZMod 2) (j : α) : flipBit (flipBit y j) j = y := by
  funext a
  by_cases ha : a = j
  · subst ha
    have h2 : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
    simp [flipBit, h2]
  · simp [flipBit, ha]

theorem flipBit_involutive (j : α) : Function.Involutive (fun y : α → ZMod 2 ↦ flipBit y j) :=
  fun y ↦ flipBit_flipBit y j

theorem flipBit_bijective (j : α) : Function.Bijective (fun y : α → ZMod 2 ↦ flipBit y j) :=
  (flipBit_involutive j).bijective

theorem flipBit_apply_eq (y : α → ZMod 2) (j : α) : flipBit y j j = y j + 1 := by
  simp [flipBit]

theorem flipBit_apply_ne (y : α → ZMod 2) {j a : α} (h : a ≠ j) : flipBit y j a = y a := by
  simp [flipBit, h]

end FlipBit

/-! ### Algorithm 3: Random Walk PDT Simulator (`sec-binCliqueResLin.tex:169-206`) -/

section Alg3Simulator

/-- State of Algorithm 3: current subtree `tree`, current block-respecting affine substitution
`sub`, collected vertex-block pairs `chosen`, and a boolean flag `advanced`. -/
structure SimState (ι α O : Type*) [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] where
  /-- Current subtree of the PDT. -/
  tree : PDT (ι × α) O
  /-- Current affine substitution (encoding `F` and `L`). -/
  sub : AffineSub ι α
  /-- Set of `(block, vector)` assignments accumulated in `C`. -/
  chosen : Finset (ι × (α → ZMod 2))
  /-- Whether the last step decreased tree depth (or was already at a leaf). -/
  advanced : Bool

variable {ι α O : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- Initial state of Algorithm 3 on parity decision tree `T`. -/
@[expose] def SimState.init (T : PDT (ι × α) O) : SimState ι α O where
  tree := T
  sub := AffineSub.id ι α
  chosen := ∅
  advanced := true

/-- Initial tree field of `SimState.init T`. -/
@[simp] theorem SimState.init_tree (T : PDT (ι × α) O) : (SimState.init T).tree = T := rfl

/-- Initial substitution field of `SimState.init T`. -/
@[simp] theorem SimState.init_sub (T : PDT (ι × α) O) :
    (SimState.init T).sub = AffineSub.id ι α := rfl

/-- Initial chosen set of `SimState.init T`. -/
@[simp] theorem SimState.init_chosen (T : PDT (ι × α) O) : (SimState.init T).chosen = ∅ := rfl

/-- Initial `advanced` flag of `SimState.init T`. -/
@[simp] theorem SimState.init_advanced (T : PDT (ι × α) O) :
    (SimState.init T).advanced = true := rfl

/-- Uniform distribution over `ZMod 2`. -/
@[expose] def uniformBitPMF : PMF (ZMod 2) :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.univ : Finset (ZMod 2)) Finset.univ_nonempty

/-- One iteration of Algorithm 3 (`sec-binCliqueResLin.tex:179-200`) given block domains `A`
with `hA : ∀ i, (A i).Nonempty`. If already at a leaf, stays at the leaf with `advanced = true`. -/
@[expose] def alg3Step (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (st : SimState ι α O) : PMF (SimState ι α O) :=
  match st.tree with
  | .leaf o => PMF.pure { st with tree := .leaf o, advanced := true }
  | .node P' l r =>
    let pair := st.sub.substForm P'
    let Prem := pair.1
    let crem := pair.2
    if hnz : ∃ p : ι × α, Prem p ≠ 0 then
      let p₀ : ι × α := hnz.choose
      let i₀ : ι := p₀.1
      let j₀ : α := p₀.2
      have hi₀ : i₀ ∈ st.sub.free := by
        by_contra hnot
        exact hnz.choose_spec (st.sub.substForm_support P' hnot)
      let row_j₀ : ι × α → ZMod 2 := fun q ↦
        if q.1 ∈ st.sub.free.erase i₀ then Prem q else 0
      have hrow : ∀ q, q.1 ∉ st.sub.free.erase i₀ → row_j₀ q = 0 :=
        fun _ hq ↦ by dsimp only [row_j₀]; simp only [hq, ↓reduceIte]
      (Cslib.Probability.PMF.uniformOfFinset (A i₀) (hA i₀)).bind fun y ↦
        if flipBit y j₀ ∈ A i₀ then
          uniformBitPMF.map fun b ↦
            let cj₀ := b + crem + ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a
            let sub' := st.sub.fixBlock i₀ hi₀ j₀ cj₀ y row_j₀ hrow
            let nextTree := if b = 0 then l else r
            ⟨nextTree, sub', insert (i₀, y) (insert (i₀, flipBit y j₀) st.chosen), true⟩
        else
          let sub' := st.sub.fixBlock i₀ hi₀ j₀ (y j₀) y (fun _ ↦ 0) (fun _ _ ↦ rfl)
          PMF.pure ⟨.node P' l r, sub', insert (i₀, y) st.chosen, false⟩
    else
      PMF.pure ⟨if crem = 0 then l else r, st.sub, st.chosen, true⟩

/-- Run Algorithm 3 for `n` steps from `SimState.init T`. -/
@[expose] def alg3Run (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) : ℕ → PMF (SimState ι α O)
  | 0 => PMF.pure (SimState.init T)
  | n + 1 => (alg3Run A hA T n).bind (alg3Step A hA)

/-- `alg3Step` on a leaf state stays at the leaf with `advanced = true`. -/
theorem alg3Step_leaf (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    {st : SimState ι α O} {o : O} (htr : st.tree = .leaf o) :
    alg3Step A hA st = PMF.pure { st with tree := .leaf o, advanced := true } := by
  simp [alg3Step, htr]

/-- `alg3Step` on an internal node state. -/
theorem alg3Step_node (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    {st : SimState ι α O} {P' : LinearForm (ι × α)} {l r : PDT (ι × α) O}
    (htr : st.tree = .node P' l r) :
    alg3Step A hA st =
      let pair := st.sub.substForm P'
      let Prem := pair.1
      let crem := pair.2
      if hnz : ∃ p : ι × α, Prem p ≠ 0 then
        let p₀ : ι × α := hnz.choose
        let i₀ : ι := p₀.1
        let j₀ : α := p₀.2
        have hi₀ : i₀ ∈ st.sub.free := by
          by_contra hnot
          exact hnz.choose_spec (st.sub.substForm_support P' hnot)
        let row_j₀ : ι × α → ZMod 2 := fun q ↦
          if q.1 ∈ st.sub.free.erase i₀ then Prem q else 0
        have hrow : ∀ q, q.1 ∉ st.sub.free.erase i₀ → row_j₀ q = 0 :=
          fun _ hq ↦ by dsimp only [row_j₀]; simp only [hq, ↓reduceIte]
        (Cslib.Probability.PMF.uniformOfFinset (A i₀) (hA i₀)).bind fun y ↦
          if flipBit y j₀ ∈ A i₀ then
            uniformBitPMF.map fun b ↦
              let cj₀ := b + crem + ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a
              let sub' := st.sub.fixBlock i₀ hi₀ j₀ cj₀ y row_j₀ hrow
              let nextTree := if b = 0 then l else r
              ⟨nextTree, sub', insert (i₀, y) (insert (i₀, flipBit y j₀) st.chosen), true⟩
          else
            let sub' := st.sub.fixBlock i₀ hi₀ j₀ (y j₀) y (fun _ ↦ 0) (fun _ _ ↦ rfl)
            PMF.pure ⟨.node P' l r, sub', insert (i₀, y) st.chosen, false⟩
      else
        PMF.pure ⟨if crem = 0 then l else r, st.sub, st.chosen, true⟩ := by
  simp only [alg3Step, htr]

/-- Base case of `alg3Run`. -/
@[simp] theorem alg3Run_zero (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) : alg3Run A hA T 0 = PMF.pure (SimState.init T) := rfl

/-- Step equation of `alg3Run`. -/
theorem alg3Run_succ (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) (n : ℕ) :
    alg3Run A hA T (n + 1) = (alg3Run A hA T n).bind (alg3Step A hA) := rfl

/-- Invariant satisfied by every reachable state of Algorithm 3 (`Lemma 5.8`, BI25 Lemma 4.1). -/
@[expose] def SimInv (A : ι → Finset (α → ZMod 2)) (T : PDT (ι × α) O)
    (st : SimState ι α O) : Prop :=
  (∀ u ∈ st.chosen, u.1 ∉ st.sub.free ∧ u.2 ∈ A u.1) ∧
  (∀ (z : ι × α → ZMod 2) (i : ι), i ∉ st.sub.free →
    (i, fun a ↦ st.sub.eval z (i, a)) ∈ st.chosen) ∧
  (∀ z : ι × α → ZMod 2, T.eval (st.sub.eval z) = st.tree.eval (st.sub.eval z)) ∧
  (∀ i : ι, (st.chosen.filter fun u ↦ u.1 = i).card ≤ 2)

theorem simInv_init (A : ι → Finset (α → ZMod 2)) (T : PDT (ι × α) O) :
    SimInv A T (SimState.init T) := by
  refine ⟨fun u hu ↦ absurd hu (Finset.notMem_empty u),
    fun _ i hi ↦ absurd (Finset.mem_univ i) hi,
    fun z ↦ by simp [SimState.init],
    fun i ↦ by simp [SimState.init]⟩

/-- Helper: substituting `sub.fixBlock` for the solved equation `Prem.eval + crem = b` gives
`P'.eval (sub'.eval z) = b` identically in `z`. -/
private theorem eval_fixBlock_eq_bit (sub : AffineSub ι α) (P' : LinearForm (ι × α))
    (i₀ : ι) (hi₀ : i₀ ∈ sub.free) (j₀ : α) (hPrem1 : (sub.substForm P').1 (i₀, j₀) = 1)
    (y : α → ZMod 2) (b : ZMod 2) (z : ι × α → ZMod 2) :
    let Prem := (sub.substForm P').1
    let crem := (sub.substForm P').2
    let row_j₀ : ι × α → ZMod 2 := fun q ↦ if q.1 ∈ sub.free.erase i₀ then Prem q else 0
    let cj₀ := b + crem + ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a
    let sub' := sub.fixBlock i₀ hi₀ j₀ cj₀ y row_j₀
      (fun _ hq ↦ by dsimp only [row_j₀]; simp only [hq, ↓reduceIte])
    P'.eval (sub'.eval z) = b := by
  intro Prem crem row_j₀ cj₀ sub'
  rw [AffineSub.eval_fixBlock, sub.substForm_eval P']
  let z' : ι × α → ZMod 2 := fun q ↦
    if q.1 = i₀ then
      if q.2 = j₀ then cj₀ + ∑ r : ι × α, row_j₀ r * z r else y q.2
    else z q
  have hPsum : Prem.eval z' =
      Prem (i₀, j₀) * (cj₀ + ∑ r : ι × α, row_j₀ r * z r) +
      (∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a) +
      ∑ r : ι × α, row_j₀ r * z r := by
    rw [LinearForm.eval_eq_sum, Fintype.sum_prod_type,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hblk : ∑ a : α, Prem (i₀, a) * z' (i₀, a) =
        Prem (i₀, j₀) * (cj₀ + ∑ r : ι × α, row_j₀ r * z r) +
        ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      congr 1
      · simp [z']
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne : a ≠ j₀ := (Finset.mem_erase.1 ha).1
        simp [z', hne]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ a : α, Prem (i, a) * z' (i, a) =
        ∑ r : ι × α, row_j₀ r * z r := by
      rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : ∑ a : α, row_j₀ (i₀, a) * z (i₀, a) = 0 := by simp [row_j₀]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
      by_cases hiF : i ∈ sub.free
      · simp [z', row_j₀, hne, hiF]
      · have h0P : Prem (i, a) = 0 := sub.substForm_support P' (q := (i, a)) hiF
        simp [row_j₀, hne, hiF, h0P]
    rw [hblk, hrest]
  change Prem.eval z' + crem = b
  rw [hPsum]
  dsimp only [Prem]
  rw [hPrem1, one_mul]
  dsimp only [cj₀]
  have hself : ∀ w : ZMod 2, w + w = 0 := by decide
  set s₁ := ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a
  set s₂ := ∑ r : ι × α, row_j₀ r * z r
  calc b + crem + s₁ + s₂ + s₁ + s₂ + crem
      = b + (crem + crem) + (s₁ + s₁) + (s₂ + s₂) := by ring
    _ = b := by rw [hself crem, hself s₁, hself s₂]; ring

/-- One-step preservation of **Lemma 5.8 (`lemma:simulation-properties`)** and step budget. -/
theorem simInv_step (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) {st st' : SimState ι α O}
    (hinv : SimInv A T st) (hmem : st' ∈ (alg3Step A hA st).support) :
    SimInv A T st' ∧
    st'.chosen.card ≤ st.chosen.card + 2 ∧
    st'.tree.depth ≤ st.tree.depth ∧
    st'.sub.free.card ≤ st.sub.free.card ∧
    (st'.tree.depth < st.tree.depth ∨ st'.sub.free.card < st.sub.free.card ∨
      st.tree.depth = 0) := by
  rcases hinv with ⟨hchA, hext, heval, hcard2⟩
  cases htr : st.tree with
  | leaf o =>
    simp only [alg3Step, htr, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    refine ⟨⟨hchA, hext, by simpa [htr] using heval, hcard2⟩,
      Nat.le_add_right _ 2, le_rfl, le_rfl, Or.inr (Or.inr rfl)⟩
  | node P' l r =>
    simp only [alg3Step, htr] at hmem
    by_cases hnz : ∃ p : ι × α, (st.sub.substForm P').1 p ≠ 0
    · simp only [hnz, ↓reduceDIte] at hmem
      set p₀ := hnz.choose
      set i₀ := p₀.1
      set j₀ := p₀.2
      have hi₀ : i₀ ∈ st.sub.free := by
        by_contra hnot
        exact hnz.choose_spec (st.sub.substForm_support P' hnot)
      have hPrem1 : (st.sub.substForm P').1 (i₀, j₀) = 1 := by
        have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact h2 _ hnz.choose_spec
      rw [PMF.mem_support_bind_iff] at hmem
      obtain ⟨y, hy_supp, hmem'⟩ := hmem
      have hyA : y ∈ A i₀ := by
        rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFinset_apply] at hy_supp
        by_contra hny
        have hny' : y ∉ A hnz.choose.1 := hny
        exact hy_supp (by simp only [hny', ↓reduceIte])
      have hi₀_not_ch : ∀ u ∈ st.chosen, u.1 ≠ i₀ := fun u hu heq ↦
        (hchA u hu).1 (heq ▸ hi₀)
      split_ifs at hmem' with hfl'
      · have hfl : flipBit y j₀ ∈ A i₀ := hfl'
        rw [PMF.mem_support_map_iff] at hmem'
        obtain ⟨b, _, rfl⟩ := hmem'
        let Prem := (st.sub.substForm P').1
        let crem := (st.sub.substForm P').2
        let row_j₀ : ι × α → ZMod 2 := fun q ↦ if q.1 ∈ st.sub.free.erase i₀ then Prem q else 0
        let cj₀ := b + crem + ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a
        let sub' := st.sub.fixBlock i₀ hi₀ j₀ cj₀ y row_j₀
          (fun _ hq ↦ by dsimp only [row_j₀]; simp only [hq, ↓reduceIte])
        have hPb : ∀ z : ι × α → ZMod 2, P'.eval (sub'.eval z) = b :=
          fun z ↦ eval_fixBlock_eq_bit st.sub P' i₀ hi₀ j₀ hPrem1 y b z
        have hdt_le : (if b = 0 then l else r).depth ≤ (PDT.node P' l r).depth := by
          by_cases hb0 : b = 0 <;> simp [hb0, PDT.depth] <;> omega
        refine ⟨⟨?_, ?_, ?_, ?_⟩,
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1),
          hdt_le, Finset.card_erase_le, Or.inr (Or.inl (Finset.card_erase_lt_of_mem hi₀))⟩
        · intro u hu
          rcases Finset.mem_insert.1 hu with rfl | hu1
          · exact ⟨by simp [AffineSub.fixBlock], hyA⟩
          · rcases Finset.mem_insert.1 hu1 with rfl | hu2
            · exact ⟨by simp [AffineSub.fixBlock], hfl⟩
            · exact ⟨fun h ↦ (hchA u hu2).1 (Finset.mem_of_mem_erase h), (hchA u hu2).2⟩
        · intro z i hi
          by_cases hii₀ : i = i₀
          · subst hii₀
            let v : α → ZMod 2 := fun a ↦ sub'.eval z (i₀, a)
            have hv_other : ∀ a ≠ j₀, v a = y a := by
              intro a ha
              simp only [v, sub', AffineSub.eval_fixBlock]
              rw [st.sub.eval_free _ (p := (i₀, a)) hi₀]
              simp [ha]
            have h2bit : v j₀ = y j₀ ∨ v j₀ = y j₀ + 1 := by
              have h2 : ∀ x y : ZMod 2, x = y ∨ x = y + 1 := by decide
              exact h2 _ _
            rcases h2bit with hsame | hdiff
            · have hveq : v = y := by
                funext a
                by_cases ha : a = j₀
                · subst ha; exact hsame
                · exact hv_other a ha
              change (i₀, v) ∈ _
              rw [hveq]; exact Finset.mem_insert_self _ _
            · have hveq : v = flipBit y j₀ := by
                funext a
                by_cases ha : a = j₀
                · subst ha; simpa [flipBit] using hdiff
                · simp [flipBit, ha, hv_other a ha]
              change (i₀, v) ∈ _
              rw [hveq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hiF : i ∉ st.sub.free := fun h ↦ hi (Finset.mem_erase.2 ⟨hii₀, h⟩)
            rw [AffineSub.eval_fixBlock]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hext _ i hiF))
        · intro z
          have hT' : T.eval (sub'.eval z) = (PDT.node P' l r).eval (sub'.eval z) := by
            rw [AffineSub.eval_fixBlock, ← htr]
            exact heval _
          change T.eval (sub'.eval z) = (if b = 0 then l else r).eval (sub'.eval z)
          rw [hT', PDT.eval, hPb z]
          by_cases hb0 : b = 0 <;> simp only [hb0, ↓reduceIte]
        · intro i
          by_cases hii₀ : i = i₀
          · subst hii₀
            have hempty : st.chosen.filter (fun u ↦ u.1 = i₀) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              exact fun u hu ↦ hi₀_not_ch u hu
            rw [Finset.filter_insert, Finset.filter_insert, hempty]
            split_ifs
            · exact (Finset.card_insert_le _ _).trans (by simp)
            · simp
          · rw [Finset.filter_insert, Finset.filter_insert]
            split_ifs with h1
            · exact absurd (Eq.symm h1) hii₀
            · exact hcard2 i
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hmem'
        subst hmem'
        refine ⟨⟨?_, ?_, ?_, ?_⟩,
          (Finset.card_insert_le _ _).trans (by omega),
          le_rfl, Finset.card_erase_le, Or.inr (Or.inl (Finset.card_erase_lt_of_mem hi₀))⟩
        · intro u hu
          rcases Finset.mem_insert.1 hu with rfl | hu'
          · exact ⟨by simp [AffineSub.fixBlock], hyA⟩
          · exact ⟨fun h ↦ (hchA u hu').1 (Finset.mem_of_mem_erase h), (hchA u hu').2⟩
        · intro z i hi
          rw [AffineSub.eval_fixBlock]
          by_cases hii₀ : i = i₀
          · subst hii₀
            refine Finset.mem_insert_self _ _ |> Eq.subst (motive := fun v ↦ (i₀, v) ∈ _) ?_
            funext a
            rw [st.sub.eval_free _ (p := (i₀, a)) hi₀]
            split_ifs with h1 h2
            · simp only [zero_mul, Finset.sum_const_zero, add_zero]
              exact congrArg y h2
            · rfl
            · exact absurd rfl h1
          · have hiF : i ∉ st.sub.free := fun h ↦ hi (Finset.mem_erase.2 ⟨hii₀, h⟩)
            exact Finset.mem_insert_of_mem (hext _ i hiF)
        · intro z
          rw [AffineSub.eval_fixBlock, ← htr]
          exact heval _
        · intro i
          by_cases hii₀ : i = i₀
          · subst hii₀
            have hempty : st.chosen.filter (fun u ↦ u.1 = i₀) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              exact fun u hu ↦ hi₀_not_ch u hu
            rw [Finset.filter_insert, hempty]
            split_ifs <;> simp
          · rw [Finset.filter_insert]
            split_ifs with h1
            · exact absurd (Eq.symm h1) hii₀
            · exact hcard2 i
    · simp only [hnz, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
      push Not at hnz
      subst hmem
      have hdt_lt : (if (st.sub.substForm P').2 = 0 then l else r).depth <
          (PDT.node P' l r).depth := by
        by_cases hc : (st.sub.substForm P').2 = 0 <;> simp [hc, PDT.depth]
      refine ⟨⟨hchA, hext, fun z ↦ ?_, hcard2⟩,
        Nat.le_add_right _ 2, le_of_lt hdt_lt, le_rfl, Or.inl hdt_lt⟩
      have hT := heval z
      rw [htr, PDT.eval, st.sub.substForm_eval P'] at hT
      have hzero : (st.sub.substForm P').1.eval z = 0 := by
        rw [LinearForm.eval_eq_sum]
        exact Finset.sum_eq_zero fun p _ ↦ by simp [hnz p]
      rw [hzero, zero_add] at hT
      by_cases hc : (st.sub.substForm P').2 = 0 <;> simpa [hc] using hT

/-- **Lemma 5.8 (`lemma:simulation-properties`, Byramji–Impagliazzo 2025 Lemma 4.1)**:
Every state `st` reachable in `n` iterations of Algorithm 3 satisfies `SimInv A T st` and
`st.chosen.card ≤ 2 * n`. -/
theorem lemma_simulation_properties (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) (n : ℕ) {st : SimState ι α O}
    (hmem : st ∈ (alg3Run A hA T n).support) :
    SimInv A T st ∧ st.chosen.card ≤ 2 * n := by
  induction n generalizing st with
  | zero =>
    simp only [alg3Run, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    exact ⟨simInv_init A T, by simp [SimState.init]⟩
  | succ n ih =>
    simp only [alg3Run, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st₀, hst₀, hstep⟩ := hmem
    obtain ⟨hinv₀, hcard₀⟩ := ih hst₀
    obtain ⟨hinv, hcard, _, _, _⟩ := simInv_step A hA T hinv₀ hstep
    exact ⟨hinv, by omega⟩

/-- Termination bound: after `Fintype.card ι + T.depth` iterations, every state in the support of
Algorithm 3 has reached a leaf of `T`. -/
theorem alg3Run_reaches_leaf (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) (n : ℕ) {st : SimState ι α O}
    (hmem : st ∈ (alg3Run A hA T n).support) :
    st.tree.depth + st.sub.free.card + n ≤ T.depth + Fintype.card ι ∨ st.tree.depth = 0 := by
  induction n generalizing st with
  | zero =>
    simp only [alg3Run, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    left
    simp [SimState.init, AffineSub.id]
  | succ n ih =>
    simp only [alg3Run, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st₀, hst₀, hstep⟩ := hmem
    have hinv₀ := (lemma_simulation_properties A hA T n hst₀).1
    obtain ⟨_, _, hdt_le, hfr_le, hprog⟩ := simInv_step A hA T hinv₀ hstep
    rcases ih hst₀ with hpot | hzero
    · rcases hprog with hdt | hfr | h0
      · left; omega
      · left; omega
      · right; omega
    · right; omega

/-! ### Lemma 5.9 (`lemma:PDTwalkRelation`, Byramji–Impagliazzo 2025 Lemma 4.2) -/

/-- Distribution of `st.tree.eval (st.sub.eval z)` when `z ~ blockProductUniformPMF A`. -/
def condOutputDist (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (st : SimState ι α O) : PMF O :=
  (blockProductUniformPMF A hA).map fun z ↦ st.tree.eval (st.sub.eval z)

/-- Helper: updating block `i₀` in `z ~ blockProductUniformPMF A` with an independent draw
`y ~ Uniform(A i₀)` preserves `blockProductUniformPMF A`. -/
private theorem blockProductUniformPMF_bind_update (A : ι → Finset (α → ZMod 2))
    (hA : ∀ i, (A i).Nonempty) (i₀ : ι) :
    ((blockProductUniformPMF A hA).bind fun z ↦
      (Cslib.Probability.PMF.uniformOfFinset (A i₀) (hA i₀)).map fun y ↦
        fun q : ι × α ↦ if q.1 = i₀ then y q.2 else z q) =
      blockProductUniformPMF A hA := by
  ext w
  simp only [PMF.bind_apply, PMF.map_apply, blockProductUniformPMF_apply,
    Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases hw : w ∈ blockProductSet A
  · have hwi₀ : (fun a ↦ w (i₀, a)) ∈ A i₀ := mem_blockProductSet_iff.1 hw i₀
    let fib : Finset (ι × α → ZMod 2) :=
      (blockProductSet A).filter fun z ↦ ∀ i ≠ i₀, ∀ a, z (i, a) = w (i, a)
    have hfib_card : fib.card = (A i₀).card := by
      refine Finset.card_bij (fun z _ ↦ fun a ↦ z (i₀, a)) ?_ ?_ ?_
      · intro z hz
        exact mem_blockProductSet_iff.1 (Finset.mem_filter.1 hz).1 i₀
      · intro z₁ hz₁ z₂ hz₂ heq
        have h1 := (Finset.mem_filter.1 hz₁).2
        have h2 := (Finset.mem_filter.1 hz₂).2
        funext ⟨i, a⟩
        by_cases hi : i = i₀
        · subst hi; exact congrFun heq a
        · exact (h1 i hi a).trans (h2 i hi a).symm
      · intro u hu
        let z : ι × α → ZMod 2 := fun q ↦ if q.1 = i₀ then u q.2 else w q
        refine ⟨z, Finset.mem_filter.2 ⟨mem_blockProductSet_iff.2 fun i ↦ ?_, ?_⟩, ?_⟩
        · by_cases hi : i = i₀
          · subst hi; simpa [z] using hu
          · simpa [z, hi] using mem_blockProductSet_iff.1 hw i
        · intro i hi a; simp [z, hi]
        · funext a; simp [z]
    rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ fib)]
    · trans (∑ _z ∈ fib, ((blockProductSet A).card : ENNReal)⁻¹ * ((A i₀).card : ENNReal)⁻¹)
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzP : z ∈ blockProductSet A := (Finset.mem_filter.1 hz).1
        have hzEq : ∀ i ≠ i₀, ∀ a, z (i, a) = w (i, a) := (Finset.mem_filter.1 hz).2
        simp only [hzP, ↓reduceIte]
        congr 1
        rw [tsum_eq_single (fun a ↦ w (i₀, a))]
        · have heqw : w = fun q ↦ if q.1 = i₀ then w (i₀, q.2) else z q := by
            funext ⟨i, a⟩
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi, hzEq i hi a]
          rw [← heqw]
          simp only [↓reduceIte, hwi₀]
        · intro y hy
          have hne : w ≠ fun q ↦ if q.1 = i₀ then y q.2 else z q := by
            intro h
            apply hy
            funext a
            have ha := congrFun h (i₀, a)
            simpa using ha.symm
          simp [hne]
      · rw [Finset.sum_const, nsmul_eq_mul, hfib_card, ← mul_assoc,
          mul_comm ((A i₀).card : ENNReal), mul_assoc]
        have hpos : (A i₀).card ≠ 0 := (Finset.Nonempty.card_pos (hA i₀)).ne'
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos) (ENNReal.natCast_ne_top _), mul_one]
        simp only [hw, ↓reduceIte]
    · intro z _ hnfib
      by_cases hzP : z ∈ blockProductSet A
      · have hdiff : ∃ i ≠ i₀, ∃ a, z (i, a) ≠ w (i, a) := by
          by_contra h
          push Not at h
          exact hnfib (Finset.mem_filter.2 ⟨hzP, h⟩)
        obtain ⟨i, hi, a, hne⟩ := hdiff
        have hzero : ∀ y : α → ZMod 2, w ≠ fun q ↦ if q.1 = i₀ then y q.2 else z q := by
          intro y heq
          have ha := congrFun heq (i, a)
          simp only [hi, ↓reduceIte] at ha
          exact hne ha.symm
        simp only [hzP, ↓reduceIte]
        rw [mul_eq_zero]
        right
        exact tsum_eq_zero_iff.2 fun y ↦ by simp [hzero y]
      · simp [hzP]
  · simp only [hw, ↓reduceIte]
    rw [tsum_eq_zero_iff]
    intro z
    by_cases hzP : z ∈ blockProductSet A
    · simp only [hzP, ↓reduceIte]
      rw [mul_eq_zero]
      right
      refine tsum_eq_zero_iff.2 fun y ↦ ?_
      by_cases heq : w = fun q ↦ if q.1 = i₀ then y q.2 else z q
      · simp only [heq, ↓reduceIte]
        by_cases hyA : y ∈ A i₀
        · exfalso
          apply hw
          rw [heq, mem_blockProductSet_iff]
          intro i
          by_cases hi : i = i₀
          · subst hi; simpa using hyA
          · simpa [hi] using mem_blockProductSet_iff.1 hzP i
        · simp [hyA]
      · simp [heq]
    · simp [hzP]

/-- Key single-step invariance for **Lemma 5.9 (`lemma:PDTwalkRelation`)**:
one step of Algorithm 3 preserves `condOutputDist`. -/
theorem alg3Step_bind_condOutputDist (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (st : SimState ι α O) :
    (alg3Step A hA st).bind (condOutputDist A hA) = condOutputDist A hA st := by
  classical
  cases htr : st.tree with
  | leaf o =>
    simp [alg3Step, htr, condOutputDist, PDT.eval]
  | node P' l r =>
    simp only [alg3Step, htr]
    by_cases hnz : ∃ p : ι × α, (st.sub.substForm P').1 p ≠ 0
    · simp only [hnz, ↓reduceDIte]
      set p₀ := hnz.choose
      set i₀ := p₀.1
      set j₀ := p₀.2
      have hi₀ : i₀ ∈ st.sub.free := by
        by_contra hnot
        exact hnz.choose_spec (st.sub.substForm_support P' hnot)
      have hPrem1 : (st.sub.substForm P').1 (i₀, j₀) = 1 := by
        have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact h2 _ hnz.choose_spec
      let Prem := (st.sub.substForm P').1
      let crem := (st.sub.substForm P').2
      let row_j₀ : ι × α → ZMod 2 := fun q ↦ if q.1 ∈ st.sub.free.erase i₀ then Prem q else 0
      have hrow : ∀ q, q.1 ∉ st.sub.free.erase i₀ → row_j₀ q = 0 :=
        fun _ hq ↦ by dsimp only [row_j₀]; simp only [hq, ↓reduceIte]
      have hrhs : condOutputDist A hA st =
          (blockProductUniformPMF A hA).bind fun z ↦
            (Cslib.Probability.PMF.uniformOfFinset (A i₀) (hA i₀)).map fun y ↦
              (PDT.node P' l r).eval
                (st.sub.eval fun q ↦ if q.1 = i₀ then y q.2 else z q) := by
        conv_lhs =>
          rw [condOutputDist, htr, ← blockProductUniformPMF_bind_update A hA i₀, PMF.map_bind]
        congr 1; funext z
        rw [PMF.map_comp]
        rfl
      rw [hrhs, PMF.bind_bind]
      have hinner : ∀ y : α → ZMod 2,
          (if flipBit y j₀ ∈ A i₀ then
            uniformBitPMF.map fun b ↦
              ⟨if b = 0 then l else r,
                st.sub.fixBlock i₀ hi₀ j₀
                  (b + crem + ∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a) y row_j₀ hrow,
                insert (i₀, y) (insert (i₀, flipBit y j₀) st.chosen), true⟩
          else
            PMF.pure ⟨.node P' l r,
              st.sub.fixBlock i₀ hi₀ j₀ (y j₀) y (fun _ ↦ 0) (fun _ _ ↦ rfl),
              insert (i₀, y) st.chosen, false⟩).bind
            (condOutputDist A hA) =
          (blockProductUniformPMF A hA).bind fun z ↦
            if flipBit y j₀ ∈ A i₀ then
              uniformBitPMF.map fun b ↦
                (PDT.node P' l r).eval
                  (st.sub.eval fun q ↦
                    if q.1 = i₀ then
                      if q.2 = j₀ then b + crem +
                        (∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a) +
                        ∑ r : ι × α, row_j₀ r * z r
                      else y q.2
                    else z q)
            else
              PMF.pure ((PDT.node P' l r).eval
                (st.sub.eval fun q ↦ if q.1 = i₀ then y q.2 else z q)) := by
        intro y
        by_cases hfl : flipBit y j₀ ∈ A i₀
        · simp only [hfl, ↓reduceIte]
          rw [PMF.bind_map]
          simp only [condOutputDist, Function.comp_def, PMF.map]
          rw [PMF.bind_comm]
          congr 1; funext z
          congr 1; funext b
          have hPb := eval_fixBlock_eq_bit st.sub P' i₀ hi₀ j₀ hPrem1 y b z
          dsimp only [] at hPb
          rw [AffineSub.eval_fixBlock] at hPb ⊢
          congr 1
          rw [PDT.eval, hPb]
          by_cases hb0 : b = 0 <;> simp [hb0]
        · simp only [hfl, ↓reduceIte]
          rw [PMF.pure_bind, condOutputDist, PMF.map]
          congr 1; funext z
          simp only [Function.comp_def]
          rw [AffineSub.eval_fixBlock]
          congr 3
          funext ⟨i, a⟩
          by_cases hi : i = i₀
          · subst hi
            by_cases ha : a = j₀
            · subst ha; simp
            · simp [ha]
          · simp [hi]
      refine (congrArg (PMF.bind (Cslib.Probability.PMF.uniformOfFinset (A i₀) (hA i₀)))
        (funext hinner)).trans ?_
      rw [PMF.bind_comm]
      congr 1; funext z
      ext o
      let f : (α → ZMod 2) → O := fun w ↦
        (PDT.node P' l r).eval (st.sub.eval fun q ↦ if q.1 = i₀ then w q.2 else z q)
      let g : (α → ZMod 2) → ENNReal := fun w ↦
        if o = f w then ((A i₀).card : ENNReal)⁻¹ else 0
      simp only [PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.uniformOfFinset_apply]
      trans (∑ y ∈ A i₀, if flipBit y j₀ ∈ A i₀ then
          (2 : ENNReal)⁻¹ * (g y + g (flipBit y j₀)) else g y)
      · rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ (A i₀))]
        · refine Finset.sum_congr rfl fun y hy ↦ ?_
          simp only [hy, ↓reduceIte]
          by_cases hfl : flipBit y j₀ ∈ A i₀
          · simp only [hfl, ↓reduceIte, PMF.map_apply, uniformBitPMF,
              Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_univ, Finset.card_univ,
              ZMod.card, Nat.cast_ofNat]
            let s : ZMod 2 := crem + (∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a) +
              ∑ r : ι × α, row_j₀ r * z r
            let vecOf : ZMod 2 → (α → ZMod 2) := fun b a ↦ if a = j₀ then b + s else y a
            have hvec_eq : ∀ b : ZMod 2,
                (PDT.node P' l r).eval
                  (st.sub.eval fun q ↦
                    if q.1 = i₀ then
                      if q.2 = j₀ then b + crem +
                        (∑ a ∈ Finset.univ.erase j₀, Prem (i₀, a) * y a) +
                        ∑ r : ι × α, row_j₀ r * z r
                      else y q.2
                    else z q) = f (vecOf b) := by
              intro b
              congr 2; funext ⟨i, a⟩
              by_cases hi : i = i₀
              · subst hi
                by_cases ha : a = j₀
                · subst ha; simp [vecOf, s]; ring
                · simp [vecOf, ha]
              · simp [hi]
            have hsum2 : (∑' b : ZMod 2, if o = f (vecOf b) then (2 : ENNReal)⁻¹ else 0) =
                (2 : ENNReal)⁻¹ * ((if o = f y then 1 else 0) +
                  (if o = f (flipBit y j₀) then 1 else 0)) := by
              let b0 : ZMod 2 := y j₀ + s
              let b1 : ZMod 2 := b0 + 1
              have hne01 : b0 ≠ b1 := by
                intro h
                have hself : ∀ w : ZMod 2, w + w = 0 := by decide
                have h01 : (0 : ZMod 2) = 1 := by
                  have h' := congrArg (fun t ↦ t + b0) h
                  calc (0 : ZMod 2) = b0 + b0 := (hself b0).symm
                    _ = b0 + 1 + b0 := h'
                    _ = (b0 + b0) + 1 := by ring
                    _ = 1 := by rw [hself b0, zero_add]
                exact absurd h01 (by decide)
              have huniv2 : (Finset.univ : Finset (ZMod 2)) = {b0, b1} := by
                have hcard : ({b0, b1} : Finset (ZMod 2)).card =
                    (Finset.univ : Finset (ZMod 2)).card := by
                  rw [Finset.card_pair hne01, Finset.card_univ, ZMod.card]
                exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge).symm
              have hvb0 : vecOf b0 = y := by
                funext a
                by_cases ha : a = j₀
                · subst ha
                  have hself : ∀ w : ZMod 2, w + w = 0 := by decide
                  simp only [vecOf, ↓reduceIte, b0]
                  calc y j₀ + s + s = y j₀ + (s + s) := by ring
                    _ = y j₀ := by rw [hself s, add_zero]
                · simp [vecOf, ha]
              have hvb1 : vecOf b1 = flipBit y j₀ := by
                funext a
                by_cases ha : a = j₀
                · subst ha
                  have hself : ∀ w : ZMod 2, w + w = 0 := by decide
                  simp only [vecOf, flipBit, ↓reduceIte, b1, b0]
                  calc y j₀ + s + 1 + s = y j₀ + 1 + (s + s) := by ring
                    _ = y j₀ + 1 := by rw [hself s, add_zero]
                · simp [vecOf, flipBit, ha]
              rw [tsum_fintype, huniv2, Finset.sum_pair hne01, hvb0, hvb1]
              split_ifs <;> ring
            simp_rw [hvec_eq]
            rw [hsum2]
            dsimp only [g]
            split_ifs <;> ring
          · simp only [hfl, ↓reduceIte, PMF.pure_apply, g]
            change ((A i₀).card : ENNReal)⁻¹ * (if o = f y then 1 else 0) = _
            by_cases hof : o = f y <;> simp [hof]
        · intro y _ hy; simp [hy]
      trans (∑ y ∈ A i₀, g y)
      swap
      · symm
        rw [tsum_fintype, ← Finset.sum_subset (Finset.subset_univ (A i₀))]
        · refine Finset.sum_congr rfl fun y hy ↦ by simp [f, g, hy]
        · intro y _ hy; simp [hy]
      let lonely := (A i₀).filter fun y ↦ flipBit y j₀ ∉ A i₀
      let paired := (A i₀).filter fun y ↦ flipBit y j₀ ∈ A i₀
      have hpart : A i₀ = lonely ∪ paired := by
        ext y; simp [lonely, paired]; tauto
      have hdisj : Disjoint lonely paired := by
        rw [Finset.disjoint_filter]; intro y _ h1 h2; exact h1 h2
      have hpair_symm : ∑ y ∈ paired, g (flipBit y j₀) = ∑ y ∈ paired, g y := by
        refine Finset.sum_bij (fun y _ ↦ flipBit y j₀) ?_ ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_filter.1 hy with ⟨hyA, hflA⟩
          exact Finset.mem_filter.2 ⟨hflA, by simpa using hyA⟩
        · intro y₁ _ y₂ _ h; exact (flipBit_bijective j₀).1 h
        · intro y hy
          rcases Finset.mem_filter.1 hy with ⟨hyA, hflA⟩
          exact ⟨flipBit y j₀, Finset.mem_filter.2 ⟨hflA, by simpa using hyA⟩,
            flipBit_flipBit y j₀⟩
        · intro _ _; rfl
      have hlhs_union : (∑ y ∈ A i₀, if flipBit y j₀ ∈ A i₀ then
            (2 : ENNReal)⁻¹ * (g y + g (flipBit y j₀)) else g y) =
          (∑ y ∈ lonely, if flipBit y j₀ ∈ A i₀ then
            (2 : ENNReal)⁻¹ * (g y + g (flipBit y j₀)) else g y) +
          ∑ y ∈ paired, if flipBit y j₀ ∈ A i₀ then
            (2 : ENNReal)⁻¹ * (g y + g (flipBit y j₀)) else g y := by
        rw [Finset.sum_congr hpart fun _ _ ↦ rfl, Finset.sum_union hdisj]
      rw [hlhs_union, Finset.sum_congr hpart fun _ _ ↦ rfl, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_filter.1 hy).2]
      · have hp1 : ∑ y ∈ paired,
            (if flipBit y j₀ ∈ A i₀ then (2 : ENNReal)⁻¹ * (g y + g (flipBit y j₀)) else g y) =
            (2 : ENNReal)⁻¹ * ((∑ y ∈ paired, g y) + ∑ y ∈ paired, g (flipBit y j₀)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_filter.1 hy).2]
        rw [hp1, hpair_symm, ← two_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    · simp only [hnz, ↓reduceDIte]
      push Not at hnz
      rw [PMF.pure_bind]
      ext o
      simp only [condOutputDist, PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      have hzero : (st.sub.substForm P').1.eval z = 0 := by
        rw [LinearForm.eval_eq_sum]
        exact Finset.sum_eq_zero fun p _ ↦ by simp [hnz p]
      have hPeq : P'.eval (st.sub.eval z) = (st.sub.substForm P').2 := by
        rw [st.sub.substForm_eval P', hzero, zero_add]
      rw [htr, PDT.eval, hPeq]
      by_cases hc : (st.sub.substForm P').2 = 0 <;> simp [hc]

/-- **Lemma 5.9 (`lemma:PDTwalkRelation`, Byramji–Impagliazzo 2025 Lemma 4.2)**:
For every `n : ℕ`,
`(alg3Run A hA T n).bind (condOutputDist A hA) = (blockProductUniformPMF A hA).map (T.eval)`. -/
theorem alg3Run_bind_condOutputDist (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) (n : ℕ) :
    (alg3Run A hA T n).bind (condOutputDist A hA) =
      (blockProductUniformPMF A hA).map (T.eval) := by
  induction n with
  | zero =>
    simp [alg3Run, SimState.init, condOutputDist]
  | succ n ih =>
    rw [alg3Run, PMF.bind_bind]
    simp_rw [alg3Step_bind_condOutputDist]
    exact ih

/-- Output-leaf corollary of **Lemma 5.9**: for any `n` and any output `o`, the probability that
Algorithm 3 has reached `.leaf o` by step `n` is at most `Pr_{x ~ ∏ A_i}[T.eval x = o]`. -/
theorem lemma_PDTwalkRelation_le (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) (n : ℕ) (o : O) :
    ((alg3Run A hA T n).toOuterMeasure {st | st.tree = .leaf o}).toReal ≤
      (((blockProductUniformPMF A hA).map (T.eval)).toOuterMeasure {o}).toReal := by
  have hle : (alg3Run A hA T n).toOuterMeasure {st | st.tree = .leaf o} ≤
      ((alg3Run A hA T n).bind (condOutputDist A hA)).toOuterMeasure {o} := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun st ↦ ?_
    by_cases hst : st.tree = .leaf o
    · simp only [Set.indicator, Set.mem_ofPred_eq, hst, ↓reduceIte]
      have hcond : condOutputDist A hA st o = 1 := by
        simp only [condOutputDist, PMF.map_apply, hst, PDT.eval, ↓reduceIte]
        exact (blockProductUniformPMF A hA).tsum_coe
      rw [hcond, mul_one]
    · simp [Set.indicator, Set.mem_ofPred_eq, hst]
  rw [alg3Run_bind_condOutputDist] at hle
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle

theorem lemma_PDTwalkRelation_eq (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty)
    (T : PDT (ι × α) O) (o : O) :
    ((alg3Run A hA T (Fintype.card ι + T.depth)).toOuterMeasure {st | st.tree = .leaf o}).toReal =
      (((blockProductUniformPMF A hA).map (T.eval)).toOuterMeasure {o}).toReal := by
  have heq : (alg3Run A hA T (Fintype.card ι + T.depth)).toOuterMeasure {st | st.tree = .leaf o} =
      ((alg3Run A hA T (Fintype.card ι + T.depth)).bind (condOutputDist A hA)).toOuterMeasure
        {o} := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun st ↦ ?_
    by_cases hsupp : st ∈ (alg3Run A hA T (Fintype.card ι + T.depth)).support
    · have hleaf : st.tree.depth = 0 := by
        rcases alg3Run_reaches_leaf A hA T (Fintype.card ι + T.depth) hsupp with hpot | h0
        · omega
        · exact h0
      cases htr : st.tree with
      | leaf o' =>
        by_cases hoo : o' = o
        · subst hoo
          have hcond : condOutputDist A hA st o' = 1 := by
            simp only [condOutputDist, PMF.map_apply, htr, PDT.eval, ↓reduceIte]
            exact (blockProductUniformPMF A hA).tsum_coe
          simp [Set.indicator, Set.mem_ofPred_eq, htr, hcond]
        · have h0 : condOutputDist A hA st o = 0 := by
            simp [condOutputDist, htr, Ne.symm hoo]
          simp [Set.indicator, Set.mem_ofPred_eq, htr, hoo, h0]
      | node _ _ _ => simp [htr] at hleaf
    · rw [PMF.mem_support_iff, not_not] at hsupp
      simp [Set.indicator, hsupp]
  rw [heq, alg3Run_bind_condOutputDist]

end Alg3Simulator

end Papers.arxiv_2605_10941

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2601_18232.Defs

/-!
# Double Covers of NFGs and DE-NFGs for arXiv:2601.18232

This module formalizes graph covers and double covers of the normal factor graph
$\mathsf{N}(\boldsymbol{\theta})$ and the double-edge normal factor graph
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$, the decomposition of double covers of
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$, the orthogonal NFG transform $\boldsymbol{\Phi}$
simultaneously diagonalizing parallel and crossed edge weights, the classification of valid
transformed configurations, the double-sum expression for
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$, and the $n = 5$
configuration example.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate

/-! ### Graph Covers and Double Covers of $K_{n,n}$ -/

/-- A graph homomorphism $\pi : \widetilde{G} \to G$ is a graph cover if it maps the neighborhood
of every vertex bijectively to the neighborhood of its image. -/
def IsGraphCover {V' V : Type*} {G' : SimpleGraph V'} {G : SimpleGraph V} (π : G' →g G) : Prop :=
  ∀ v' : V', Function.Bijective (π.mapNeighborSet v')

lemma isGraphCover_def {V' V : Type*} {G' : SimpleGraph V'} {G : SimpleGraph V} (π : G' →g G) :
    IsGraphCover π ↔ ∀ v' : V', Function.Bijective (π.mapNeighborSet v') := by rfl

/-- A graph homomorphism $\pi : \widetilde{G} \to G$ is an $M$-cover if $M > 0$, $\pi$ is a graph
cover, and every vertex fiber $\pi^{-1}(\{v\})$ has cardinality $M$. -/
def IsGraphMCover {V' V : Type*} {G' : SimpleGraph V'} {G : SimpleGraph V}
    (M : ℕ) (π : G' →g G) : Prop :=
  0 < M ∧ IsGraphCover π ∧ ∀ v : V, (π ⁻¹' {v}).ncard = M

lemma isGraphMCover_def {V' V : Type*} {G' : SimpleGraph V'} {G : SimpleGraph V}
    (M : ℕ) (π : G' →g G) :
    IsGraphMCover M π ↔ 0 < M ∧ IsGraphCover π ∧ ∀ v : V, (π ⁻¹' {v}).ncard = M := by rfl

/-- Double cover of the complete bipartite graph $K_{n,n}$ parameterized by an edge-crossing
pattern `c : Fin n → Fin n → Bool` (`false` = parallel, `true` = crossed). -/
def doubleCoverKnn {n : ℕ} (c : Fin n → Fin n → Bool) :
    SimpleGraph ((Fin n ⊕ Fin n) × Fin 2) where
  Adj u v :=
    match u, v with
    | (Sum.inl i, s₁), (Sum.inr j, s₂) => s₂ = if c i j then s₁ + 1 else s₁
    | (Sum.inr j, s₂), (Sum.inl i, s₁) => s₂ = if c i j then s₁ + 1 else s₁
    | _, _ => False
  symm := ⟨by rintro ⟨a | a, s₁⟩ ⟨b | b, s₂⟩ h <;> exact h⟩
  loopless := ⟨fun u h => by rcases u with ⟨a | a, _⟩ <;> exact h⟩

/-- Canonical covering projection from `doubleCoverKnn c` onto $K_{n,n}$. -/
def doubleCoverKnnProj {n : ℕ} (c : Fin n → Fin n → Bool) :
    doubleCoverKnn c →g completeBipartiteGraph (Fin n) (Fin n) where
  toFun := Prod.fst
  map_rel' := by
    rintro ⟨i | j, s₁⟩ ⟨i' | j', s₂⟩ h
    · exact False.elim h
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim h

@[simp]
lemma doubleCoverKnnProj_apply {n : ℕ} (c : Fin n → Fin n → Bool)
    (v : (Fin n ⊕ Fin n) × Fin 2) : doubleCoverKnnProj c v = v.1 := by rfl

private lemma fin2_cross_iff (b : Bool) (s₁ s₂ : Fin 2) :
    (s₂ = if b then s₁ + 1 else s₁) ↔ (s₁ = if b then s₂ + 1 else s₂) := by
  cases b <;> fin_cases s₁ <;> fin_cases s₂ <;> decide

/-- Every crossing pattern `c : Fin n → Fin n → Bool` defines a $2$-cover of $K_{n,n}$. -/
theorem doubleCoverKnnProj_isGraphMCover {n : ℕ} (c : Fin n → Fin n → Bool) :
    IsGraphMCover 2 (doubleCoverKnnProj c) := by
  refine ⟨by decide, ?_, fun v => ?_⟩
  · rintro ⟨i | j, s⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨a₁ | j₁, t₁⟩, h₁⟩ ⟨⟨a₂ | j₂, t₂⟩, h₂⟩ heq
        · exact False.elim h₁
        · exact False.elim h₁
        · exact False.elim h₂
        · cases Sum.inr.inj (congrArg Subtype.val heq)
          have ht₁ : t₁ = if c i j₁ then s + 1 else s := h₁
          have ht₂ : t₂ = if c i j₁ then s + 1 else s := h₂
          exact Subtype.ext (Prod.ext rfl (ht₁.trans ht₂.symm))
      · rintro ⟨a | j, hw⟩
        · change (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl i) (Sum.inl a) at hw
          simp [completeBipartiteGraph] at hw
        · exact ⟨⟨(Sum.inr j, if c i j then s + 1 else s), rfl⟩, rfl⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨i₁ | b₁, t₁⟩, h₁⟩ ⟨⟨i₂ | b₂, t₂⟩, h₂⟩ heq
        · cases Sum.inl.inj (congrArg Subtype.val heq)
          exact Subtype.ext (Prod.ext rfl
            (((fin2_cross_iff (c i₁ j) t₁ s).mp h₁).trans
              ((fin2_cross_iff (c i₁ j) t₂ s).mp h₂).symm))
        · exact False.elim h₂
        · exact False.elim h₁
        · exact False.elim h₁
      · rintro ⟨i | b, hw⟩
        · exact ⟨⟨(Sum.inl i, if c i j then s + 1 else s),
            (fin2_cross_iff (c i j) _ s).mpr rfl⟩, rfl⟩
        · change (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inr j) (Sum.inr b) at hw
          simp [completeBipartiteGraph] at hw
  · have hpre : doubleCoverKnnProj c ⁻¹' {v} = {(v, (0 : Fin 2)), (v, (1 : Fin 2))} := by
      ext ⟨a, s⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, doubleCoverKnnProj_apply,
        Set.mem_insert_iff, Prod.mk.injEq]
      fin_cases s <;> simp
    rw [hpre]
    exact Set.ncard_pair fun h => absurd (congrArg Prod.snd h) (by decide : (0 : Fin 2) ≠ 1)

/-! ### Double Covers of $\mathsf{N}(\boldsymbol{\theta})$ and
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$ -/

/-- Edge weight function on a parallel (`false`) or crossed (`true`) pair of edges in a
$2$-cover of $\mathsf{N}(\boldsymbol{\theta})$. -/
def doubleCoverEdgeWeight (crossed : Bool) (θ : ℂ) (a b : Fin 2 × Fin 2) : ℂ :=
  if crossed then edgeWeight θ a.1 b.2 * edgeWeight θ a.2 b.1
  else edgeWeight θ a.1 b.1 * edgeWeight θ a.2 b.2

lemma doubleCoverEdgeWeight_def (crossed : Bool) (θ : ℂ) (a b : Fin 2 × Fin 2) :
    doubleCoverEdgeWeight crossed θ a b =
      if crossed then edgeWeight θ a.1 b.2 * edgeWeight θ a.2 b.1
      else edgeWeight θ a.1 b.1 * edgeWeight θ a.2 b.2 := by rfl

/-- Global function of the $2$-cover $\widetilde{\mathsf{N}}_c(\boldsymbol{\theta})$. -/
def nfgDoubleCoverGlobal {n : ℕ} (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → Fin 2 × Fin 2) : ℂ :=
  (∏ i : Fin n, deLeftCheck (xL i)) *
  (∏ i : Fin n, ∏ j : Fin n, doubleCoverEdgeWeight (c i j) (θ i j) (xL i j) (xR i j)) *
  (∏ j : Fin n, deRightCheck (fun i => xR i j))

lemma nfgDoubleCoverGlobal_def {n : ℕ} (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → Fin 2 × Fin 2) :
    nfgDoubleCoverGlobal c θ xL xR =
      (∏ i : Fin n, deLeftCheck (xL i)) *
      (∏ i : Fin n, ∏ j : Fin n, doubleCoverEdgeWeight (c i j) (θ i j) (xL i j) (xR i j)) *
      (∏ j : Fin n, deRightCheck (fun i => xR i j)) := by rfl

/-- Partition sum $Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta}))$ of a $2$-cover of
$\mathsf{N}(\boldsymbol{\theta})$. -/
def nfgDoubleCoverPartitionSum {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ xL : Fin n → Fin n → Fin 2 × Fin 2, ∑ xR : Fin n → Fin n → Fin 2 × Fin 2,
    nfgDoubleCoverGlobal c θ xL xR

lemma nfgDoubleCoverPartitionSum_def {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    nfgDoubleCoverPartitionSum c θ =
      ∑ xL : Fin n → Fin n → Fin 2 × Fin 2, ∑ xR : Fin n → Fin n → Fin 2 × Fin 2,
        nfgDoubleCoverGlobal c θ xL xR := by rfl

/-- Edge weight function on a parallel or crossed pair of double-edges in a $2$-cover of
$\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$ (with $\epsilon = 0$). -/
def denfgDoubleCoverEdgeWeight (crossed : Bool) (θ : ℂ)
    (a b : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℂ :=
  if crossed then deEdgeWeight θ 0 a.1 b.2 * deEdgeWeight θ 0 a.2 b.1
  else deEdgeWeight θ 0 a.1 b.1 * deEdgeWeight θ 0 a.2 b.2

lemma denfgDoubleCoverEdgeWeight_def (crossed : Bool) (θ : ℂ)
    (a b : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    denfgDoubleCoverEdgeWeight crossed θ a b =
      if crossed then deEdgeWeight θ 0 a.1 b.2 * deEdgeWeight θ 0 a.2 b.1
      else deEdgeWeight θ 0 a.1 b.1 * deEdgeWeight θ 0 a.2 b.2 := by rfl

/-- Global function of the $2$-cover
$\widetilde{\mathsf{N}}_{\mathrm{DE},c}(\boldsymbol{\theta})$. -/
def denfgDoubleCoverGlobal {n : ℕ} (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℂ :=
  (∏ i : Fin n, deLeftCheck (fun j => (xL i j).1) * deLeftCheck (fun j => (xL i j).2)) *
  (∏ i : Fin n, ∏ j : Fin n, denfgDoubleCoverEdgeWeight (c i j) (θ i j) (xL i j) (xR i j)) *
  (∏ j : Fin n, deRightCheck (fun i => (xR i j).1) * deRightCheck (fun i => (xR i j).2))

lemma denfgDoubleCoverGlobal_def {n : ℕ} (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    denfgDoubleCoverGlobal c θ xL xR =
      (∏ i : Fin n, deLeftCheck (fun j => (xL i j).1) * deLeftCheck (fun j => (xL i j).2)) *
      (∏ i : Fin n, ∏ j : Fin n, denfgDoubleCoverEdgeWeight (c i j) (θ i j) (xL i j) (xR i j)) *
      (∏ j : Fin n, deRightCheck (fun i => (xR i j).1) *
        deRightCheck (fun i => (xR i j).2)) := by rfl

/-- Partition sum $Z(\widetilde{\mathsf{N}}_{\mathrm{DE},c}(\boldsymbol{\theta}))$ of a $2$-cover
of $\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$. -/
def denfgDoubleCoverPartitionSum {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ xL : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
    ∑ xR : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      denfgDoubleCoverGlobal c θ xL xR

lemma denfgDoubleCoverPartitionSum_def {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgDoubleCoverPartitionSum c θ =
      ∑ xL : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        ∑ xR : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          denfgDoubleCoverGlobal c θ xL xR := by rfl

/-- Squared degree-$2$ Bethe partition sum
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$. -/
noncomputable def denfgBethe2PartitionSumSq {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ (n ^ 2) * ∑ c : Fin n → Fin n → Bool, (denfgDoubleCoverPartitionSum c θ).re

lemma denfgBethe2PartitionSumSq_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgBethe2PartitionSumSq θ =
      ((2 : ℝ)⁻¹) ^ (n ^ 2) *
        ∑ c : Fin n → Fin n → Bool, (denfgDoubleCoverPartitionSum c θ).re := by rfl

/-- Degree-$2$ Bethe partition sum
$Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) =
\sqrt{Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))}$. -/
noncomputable def denfgBethe2PartitionSum {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (denfgBethe2PartitionSumSq θ)

lemma denfgBethe2PartitionSum_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgBethe2PartitionSum θ = Real.sqrt (denfgBethe2PartitionSumSq θ) := by rfl

/-! ### Decomposition of Double Covers of $\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})$ -/

private lemma star_leftCheck {n : ℕ} (x : Fin n → Fin 2) : star (leftCheck x) = leftCheck x := by
  rw [leftCheck_def]; split_ifs <;> simp

private lemma star_deLeftCheck {n : ℕ} (x : Fin n → Fin 2 × Fin 2) :
    star (deLeftCheck x) = deLeftCheck x := by
  rw [deLeftCheck_def, star_mul, star_leftCheck, star_leftCheck, mul_comm]

private lemma star_deRightCheck {n : ℕ} (x : Fin n → Fin 2 × Fin 2) :
    star (deRightCheck x) = deRightCheck x := by
  rw [deRightCheck_def, rightCheck_eq_leftCheck, rightCheck_eq_leftCheck, star_mul,
    star_leftCheck, star_leftCheck, mul_comm]

private lemma star_edgeWeight (θ : ℂ) (a b : Fin 2) :
    star (edgeWeight θ a b) = edgeWeight (star θ) a b := by
  fin_cases a <;> fin_cases b <;> simp

private lemma star_doubleCoverEdgeWeight (crossed : Bool) (θ : ℂ) (a b : Fin 2 × Fin 2) :
    star (doubleCoverEdgeWeight crossed θ a b) = doubleCoverEdgeWeight crossed (star θ) a b := by
  rw [doubleCoverEdgeWeight_def, doubleCoverEdgeWeight_def]
  cases crossed <;> simp [star_edgeWeight]

private lemma nfgDoubleCoverPartitionSum_map_star {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    nfgDoubleCoverPartitionSum c (θ.map star) = star (nfgDoubleCoverPartitionSum c θ) := by
  rw [nfgDoubleCoverPartitionSum_def, nfgDoubleCoverPartitionSum_def, star_sum]
  refine Finset.sum_congr rfl fun xL _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun xR _ => ?_
  rw [nfgDoubleCoverGlobal_def, nfgDoubleCoverGlobal_def]
  simp only [Matrix.map_apply, star_mul, star_prod, star_deLeftCheck, star_deRightCheck,
    star_doubleCoverEdgeWeight]
  ring

private lemma denfgDoubleCoverEdgeWeight_eq_mul (crossed : Bool) (θ : ℂ)
    (a b : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    denfgDoubleCoverEdgeWeight crossed θ a b =
      doubleCoverEdgeWeight crossed θ (a.1.1, a.2.1) (b.1.1, b.2.1) *
      doubleCoverEdgeWeight crossed (star θ) (a.1.2, a.2.2) (b.1.2, b.2.2) := by
  rw [denfgDoubleCoverEdgeWeight_def, doubleCoverEdgeWeight_def, doubleCoverEdgeWeight_def]
  cases crossed <;> simp only [Bool.false_eq_true, ↓reduceIte, deEdgeWeight_zero_eq_mul] <;> ring

private lemma denfgDoubleCoverGlobal_eq_mul {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ)
    (xL xR : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    denfgDoubleCoverGlobal c θ xL xR =
      nfgDoubleCoverGlobal c θ (fun i j => ((xL i j).1.1, (xL i j).2.1))
        (fun i j => ((xR i j).1.1, (xR i j).2.1)) *
      nfgDoubleCoverGlobal c (θ.map star) (fun i j => ((xL i j).1.2, (xL i j).2.2))
        (fun i j => ((xR i j).1.2, (xR i j).2.2)) := by
  rw [denfgDoubleCoverGlobal_def, nfgDoubleCoverGlobal_def, nfgDoubleCoverGlobal_def]
  simp only [deLeftCheck_def, deRightCheck_def, denfgDoubleCoverEdgeWeight_eq_mul,
    Matrix.map_apply, Finset.prod_mul_distrib]
  ring

private lemma sum_doubleCover_prod_mul {n : ℕ}
    (F G : (Fin n → Fin n → Fin 2 × Fin 2) → ℂ) :
    (∑ x : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      F (fun i j => ((x i j).1.1, (x i j).2.1)) *
      G (fun i j => ((x i j).1.2, (x i j).2.2))) =
    (∑ y : Fin n → Fin n → Fin 2 × Fin 2, F y) *
    (∑ z : Fin n → Fin n → Fin 2 × Fin 2, G z) := by
  let e : (Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃
      (Fin n → Fin n → Fin 2 × Fin 2) × (Fin n → Fin n → Fin 2 × Fin 2) :=
    { toFun := fun x =>
        (fun i j => ((x i j).1.1, (x i j).2.1), fun i j => ((x i j).1.2, (x i j).2.2))
      invFun := fun p i j => (((p.1 i j).1, (p.2 i j).1), ((p.1 i j).2, (p.2 i j).2))
      left_inv := fun x => by
        funext i j; rcases hx : x i j with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp [hx]
      right_inv := fun p => by rcases p with ⟨a, b⟩; rfl }
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Double-cover decomposition:
$Z(\widetilde{\mathsf{N}}_{\mathrm{DE},c}(\boldsymbol{\theta})) =
Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta})) \cdot
\overline{Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta}))}$. -/
theorem denfgDoubleCoverPartitionSum_eq_mul_conj {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgDoubleCoverPartitionSum c θ =
      nfgDoubleCoverPartitionSum c θ * star (nfgDoubleCoverPartitionSum c θ) := by
  rw [denfgDoubleCoverPartitionSum_def]
  have hinner : ∀ xL : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (∑ xR : Fin n → Fin n → (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        denfgDoubleCoverGlobal c θ xL xR) =
      (∑ xR1, nfgDoubleCoverGlobal c θ (fun i j => ((xL i j).1.1, (xL i j).2.1)) xR1) *
      (∑ xR2, nfgDoubleCoverGlobal c (θ.map star)
        (fun i j => ((xL i j).1.2, (xL i j).2.2)) xR2) := by
    intro xL
    simp_rw [denfgDoubleCoverGlobal_eq_mul]
    exact sum_doubleCover_prod_mul _ _
  simp_rw [hinner]
  rw [sum_doubleCover_prod_mul
    (fun xL1 => ∑ xR1, nfgDoubleCoverGlobal c θ xL1 xR1)
    (fun xL2 => ∑ xR2, nfgDoubleCoverGlobal c (θ.map star) xL2 xR2)]
  rw [← nfgDoubleCoverPartitionSum_def, ← nfgDoubleCoverPartitionSum_def,
    nfgDoubleCoverPartitionSum_map_star]

/-- Squared-modulus form of the double-cover decomposition:
$Z(\widetilde{\mathsf{N}}_{\mathrm{DE},c}(\boldsymbol{\theta})) =
|Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta}))|^2$. -/
theorem denfgDoubleCoverPartitionSum_eq_normSq {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgDoubleCoverPartitionSum c θ = ((‖nfgDoubleCoverPartitionSum c θ‖ ^ 2 : ℝ) : ℂ) := by
  rw [denfgDoubleCoverPartitionSum_eq_mul_conj, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Squared degree-$2$ Bethe partition sum equals the arithmetic average of
$|Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta}))|^2$ over all $2$-covers. -/
theorem denfgBethe2PartitionSumSq_eq_avg_normSq {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgBethe2PartitionSumSq θ =
      ((2 : ℝ)⁻¹) ^ (n ^ 2) *
        ∑ c : Fin n → Fin n → Bool, ‖nfgDoubleCoverPartitionSum c θ‖ ^ 2 := by
  rw [denfgBethe2PartitionSumSq_def]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [denfgDoubleCoverPartitionSum_eq_normSq, Complex.ofReal_re]

/-- Degree-$2$ Bethe partition sum identity:
$Z_{\mathrm{B},2}(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) =
\sqrt{2^{-n^2} \sum_c |Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta}))|^2}$. -/
theorem denfgBethe2PartitionSum_eq_sqrt_avg {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgBethe2PartitionSum θ =
      Real.sqrt (((2 : ℝ)⁻¹) ^ (n ^ 2) *
        ∑ c : Fin n → Fin n → Bool, ‖nfgDoubleCoverPartitionSum c θ‖ ^ 2) := by
  rw [denfgBethe2PartitionSum_def, denfgBethe2PartitionSumSq_eq_avg_normSq]

/-! ### NFG Transform $\boldsymbol{\Phi}$ and Simultaneous Diagonalization -/

/-- $4 \times 4$ parallel edge-weight matrix $\mathbf{E}^{\mathrm{p}}_{i,j}$ indexed by
`Fin 2 × Fin 2`. -/
def edgeMatP (θ : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => doubleCoverEdgeWeight false θ a b

/-- $4 \times 4$ crossed edge-weight matrix $\mathbf{E}^{\mathrm{c}}_{i,j}$ indexed by
`Fin 2 × Fin 2`. -/
def edgeMatC (θ : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => doubleCoverEdgeWeight true θ a b

@[simp] lemma edgeMatP_apply (θ : ℂ) (a b : Fin 2 × Fin 2) :
    edgeMatP θ a b = doubleCoverEdgeWeight false θ a b := by rfl

@[simp] lemma edgeMatC_apply (θ : ℂ) (a b : Fin 2 × Fin 2) :
    edgeMatC θ a b = doubleCoverEdgeWeight true θ a b := by rfl

/-- Orthogonal symmetric $4 \times 4$ transform matrix $\boldsymbol{\Phi}$ indexed by
`Fin 2 × Fin 2`. -/
noncomputable def phiMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | (0, 0), (0, 0) => 1
    | (0, 1), (0, 1) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (0, 1), (1, 0) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (1, 0), (0, 1) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (1, 0), (1, 0) => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    | (1, 1), (1, 1) => 1
    | _, _ => 0

lemma phiMat_def (a b : Fin 2 × Fin 2) :
    phiMat a b =
      match a, b with
      | (0, 0), (0, 0) => 1
      | (0, 1), (0, 1) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | (0, 1), (1, 0) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | (1, 0), (0, 1) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | (1, 0), (1, 0) => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      | (1, 1), (1, 1) => 1
      | _, _ => 0 := by rfl

/-- Diagonal entry of $\widehat{\mathbf{E}}^{\mathrm{p}}_{i,j}$ or
$\widehat{\mathbf{E}}^{\mathrm{c}}_{i,j}$. -/
def hatEdgeWeight (crossed : Bool) (θ : ℂ) (a : Fin 2 × Fin 2) : ℂ :=
  match a with
  | (0, 0) => 1
  | (0, 1) => θ
  | (1, 0) => if crossed then -θ else θ
  | (1, 1) => θ ^ 2

@[simp] lemma hatEdgeWeight_zero_zero (crossed : Bool) (θ : ℂ) :
    hatEdgeWeight crossed θ (0, 0) = 1 := by rfl

@[simp] lemma hatEdgeWeight_zero_one (crossed : Bool) (θ : ℂ) :
    hatEdgeWeight crossed θ (0, 1) = θ := by rfl

@[simp] lemma hatEdgeWeight_one_zero (crossed : Bool) (θ : ℂ) :
    hatEdgeWeight crossed θ (1, 0) = if crossed then -θ else θ := by rfl

@[simp] lemma hatEdgeWeight_one_one (crossed : Bool) (θ : ℂ) :
    hatEdgeWeight crossed θ (1, 1) = θ ^ 2 := by rfl

/-- Transformed parallel edge-weight matrix
$\widehat{\mathbf{E}}^{\mathrm{p}}_{i,j} =
\boldsymbol{\Phi}\mathbf{E}^{\mathrm{p}}_{i,j}\boldsymbol{\Phi}$. -/
def hatEdgeMatP (θ : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a = b then hatEdgeWeight false θ a else 0

/-- Transformed crossed edge-weight matrix
$\widehat{\mathbf{E}}^{\mathrm{c}}_{i,j} =
\boldsymbol{\Phi}\mathbf{E}^{\mathrm{c}}_{i,j}\boldsymbol{\Phi}$. -/
def hatEdgeMatC (θ : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a = b then hatEdgeWeight true θ a else 0

@[simp] lemma hatEdgeMatP_apply (θ : ℂ) (a b : Fin 2 × Fin 2) :
    hatEdgeMatP θ a b = if a = b then hatEdgeWeight false θ a else 0 := by rfl

@[simp] lemma hatEdgeMatC_apply (θ : ℂ) (a b : Fin 2 × Fin 2) :
    hatEdgeMatC θ a b = if a = b then hatEdgeWeight true θ a else 0 := by rfl

private lemma inv_sqrt_two_sq :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma inv_sqrt_two_sq_add :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 := by
  rw [inv_sqrt_two_sq]; norm_num

/-- $\boldsymbol{\Phi}$ is symmetric: $\boldsymbol{\Phi}^{\mathsf{T}} = \boldsymbol{\Phi}$. -/
theorem phiMat_transpose : phiMat.transpose = phiMat := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> rfl

/-- $\boldsymbol{\Phi}$ is an involution: $\boldsymbol{\Phi}^2 = \mathbf{I}$. -/
theorem phiMat_mul_phiMat : phiMat * phiMat = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [phiMat_def, inv_sqrt_two_sq_add]

/-- The parallel and crossed edge-weight matrices commute. -/
theorem edgeMatP_comm_edgeMatC (θ : ℂ) :
    edgeMatP θ * edgeMatC θ = edgeMatC θ * edgeMatP θ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, edgeMatP_apply,
    edgeMatC_apply, doubleCoverEdgeWeight_def]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> simp

private lemma inv_sqrt_two_mul_theta_add_neg (θ : ℂ) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) = 0 :=
  add_neg_cancel _

private lemma inv_sqrt_two_mul_theta_add_self (θ : ℂ) :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = θ := by
  have h : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * θ := by ring
  rw [h, inv_sqrt_two_sq_add, one_mul]

private lemma neg_inv_sqrt_two_mul_theta_add_neg (θ : ℂ) :
    -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) +
      -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * θ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) = -θ := by
  rw [← neg_add, inv_sqrt_two_mul_theta_add_self]

/-- Simultaneous diagonalization of $\mathbf{E}^{\mathrm{p}}_{i,j}$ by $\boldsymbol{\Phi}$. -/
theorem phiMat_mul_edgeMatP_mul_phiMat (θ : ℂ) :
    phiMat * edgeMatP θ * phiMat = hatEdgeMatP θ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, edgeMatP_apply,
    doubleCoverEdgeWeight_def, hatEdgeMatP_apply]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [phiMat_def, Bool.false_eq_true, ↓reduceIte, edgeWeight_zero_zero,
      edgeWeight_one_one, edgeWeight_zero_one, edgeWeight_one_zero, hatEdgeWeight_zero_zero,
      hatEdgeWeight_zero_one, hatEdgeWeight_one_zero, hatEdgeWeight_one_one, Prod.mk.injEq,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self, and_false, false_and,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
      neg_zero, sq, inv_sqrt_two_mul_theta_add_neg, inv_sqrt_two_mul_theta_add_self]

/-- Simultaneous diagonalization of $\mathbf{E}^{\mathrm{c}}_{i,j}$ by $\boldsymbol{\Phi}$. -/
theorem phiMat_mul_edgeMatC_mul_phiMat (θ : ℂ) :
    phiMat * edgeMatC θ * phiMat = hatEdgeMatC θ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, edgeMatC_apply,
    doubleCoverEdgeWeight_def, hatEdgeMatC_apply]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [phiMat_def, ↓reduceIte, edgeWeight_zero_zero, edgeWeight_one_one,
      edgeWeight_zero_one, edgeWeight_one_zero, hatEdgeWeight_zero_zero, hatEdgeWeight_zero_one,
      hatEdgeWeight_one_zero, hatEdgeWeight_one_one, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, one_mul, mul_neg, neg_mul, neg_zero, sq]
  · exact inv_sqrt_two_mul_theta_add_self θ
  · ring
  · ring
  · exact neg_inv_sqrt_two_mul_theta_add_neg θ

private lemma doubleCoverEdgeWeight_eq_sum_phi (crossed : Bool) (θ : ℂ) (a b : Fin 2 × Fin 2) :
    doubleCoverEdgeWeight crossed θ a b =
      ∑ z : Fin 2 × Fin 2, phiMat a z * hatEdgeWeight crossed θ z * phiMat b z := by
  have hmat : (if crossed then edgeMatC θ else edgeMatP θ) =
      phiMat * (if crossed then hatEdgeMatC θ else hatEdgeMatP θ) * phiMat := by
    cases crossed <;> simp only [Bool.false_eq_true, ↓reduceIte,
      ← phiMat_mul_edgeMatP_mul_phiMat, ← phiMat_mul_edgeMatC_mul_phiMat, Matrix.mul_assoc] <;>
      rw [← Matrix.mul_assoc phiMat phiMat, phiMat_mul_phiMat, Matrix.one_mul, Matrix.mul_one]
  have hab := congrArg (fun M => M a b) hmat
  have hlhs : (if crossed then edgeMatC θ else edgeMatP θ) a b =
      doubleCoverEdgeWeight crossed θ a b := by cases crossed <;> rfl
  rw [hlhs, Matrix.mul_apply] at hab
  rw [hab]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply]
  have hdiag : ∀ w : Fin 2 × Fin 2,
      (if crossed then hatEdgeMatC θ else hatEdgeMatP θ) w z =
        if w = z then hatEdgeWeight crossed θ z else 0 := fun w => by
    cases crossed <;> simp only [Bool.false_eq_true, ↓reduceIte, hatEdgeMatP_apply,
      hatEdgeMatC_apply] <;> split_ifs with h <;> simp [h]
  simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsym : phiMat z b = phiMat b z := congrArg (fun M => M b z) phiMat_transpose
  rw [hsym]

/-! ### Transformed Check Nodes and Partition-Sum Invariance -/

/-- Transformed left check node function $\hat{f}^{\mathrm{L}}_i$ of
$\widehat{\mathsf{N}}_c(\boldsymbol{\theta})$. -/
def hatLeftCheck {n : ℕ} (x : Fin n → Fin 2 × Fin 2) : ℂ :=
  if (Finset.univ.filter fun j => x j = (1, 1)).card = 1 ∧
      ∀ j, x j = (1, 1) ∨ x j = (0, 0) then 1
  else if (Finset.univ.filter fun j => x j = (0, 1)).card = 2 ∧
      ∀ j, x j = (0, 1) ∨ x j = (0, 0) then 1
  else if (Finset.univ.filter fun j => x j = (1, 0)).card = 2 ∧
      ∀ j, x j = (1, 0) ∨ x j = (0, 0) then -1
  else 0

lemma hatLeftCheck_def {n : ℕ} (x : Fin n → Fin 2 × Fin 2) :
    hatLeftCheck x =
      if (Finset.univ.filter fun j => x j = (1, 1)).card = 1 ∧
          ∀ j, x j = (1, 1) ∨ x j = (0, 0) then 1
      else if (Finset.univ.filter fun j => x j = (0, 1)).card = 2 ∧
          ∀ j, x j = (0, 1) ∨ x j = (0, 0) then 1
      else if (Finset.univ.filter fun j => x j = (1, 0)).card = 2 ∧
          ∀ j, x j = (1, 0) ∨ x j = (0, 0) then -1
      else 0 := by rfl

/-- Transformed right check node function $\hat{f}^{\mathrm{R}}_j$ of
$\widehat{\mathsf{N}}_c(\boldsymbol{\theta})$. -/
def hatRightCheck {n : ℕ} (x : Fin n → Fin 2 × Fin 2) : ℂ := hatLeftCheck x

lemma hatRightCheck_def {n : ℕ} (x : Fin n → Fin 2 × Fin 2) :
    hatRightCheck x = hatLeftCheck x := by rfl

private def basisRow {n : ℕ} (k₁ k₂ : Fin n) : Fin n → Fin 2 × Fin 2 :=
  fun j => (if j = k₁ then 1 else 0, if j = k₂ then 1 else 0)

private lemma basisRow_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n => basisRow p.1 p.2) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  have h1 : (basisRow a₁ a₂ a₁).1 = (basisRow b₁ b₂ a₁).1 := congrArg (fun f => (f a₁).1) h
  have h2 : (basisRow a₁ a₂ a₂).2 = (basisRow b₁ b₂ a₂).2 := congrArg (fun f => (f a₂).2) h
  simp only [basisRow, ↓reduceIte] at h1 h2
  exact Prod.ext (by by_contra hne; simp [hne] at h1) (by by_contra hne; simp [hne] at h2)

private lemma deLeftCheck_basisRow {n : ℕ} (k₁ k₂ : Fin n) :
    deLeftCheck (basisRow k₁ k₂) = 1 := by
  rw [deLeftCheck_def, leftCheck_def, leftCheck_def]
  have hf1 : (Finset.univ.filter fun j : Fin n => (basisRow k₁ k₂ j).1 = 1) = {k₁} := by
    ext j; simp only [basisRow, Finset.mem_singleton]; by_cases h : j = k₁ <;> simp [h]
  have hf2 : (Finset.univ.filter fun j : Fin n => (basisRow k₁ k₂ j).2 = 1) = {k₂} := by
    ext j; simp only [basisRow, Finset.mem_singleton]; by_cases h : j = k₂ <;> simp [h]
  rw [hf1, hf2]; simp

private lemma exists_basisRow_of_deLeftCheck_ne_zero {n : ℕ} {x : Fin n → Fin 2 × Fin 2}
    (hx : deLeftCheck x ≠ 0) : ∃ k₁ k₂ : Fin n, x = basisRow k₁ k₂ := by
  rw [deLeftCheck_def, leftCheck_def, leftCheck_def] at hx
  obtain ⟨k₁, hk₁⟩ := Finset.card_eq_one.mp (by by_contra hc; exact hx (by simp [hc]) :
    (Finset.univ.filter fun j => (x j).1 = 1).card = 1)
  obtain ⟨k₂, hk₂⟩ := Finset.card_eq_one.mp (by by_contra hc; exact hx (by simp [hc]) :
    (Finset.univ.filter fun j => (x j).2 = 1).card = 1)
  refine ⟨k₁, k₂, funext fun j => Prod.ext ?_ ?_⟩
  · have hmem : (x j).1 = 1 ↔ j = k₁ := by simpa using Finset.ext_iff.mp hk₁ j
    by_cases hj : j = k₁
    · subst hj; simp only [basisRow, ↓reduceIte]; exact hmem.mpr rfl
    · simp only [basisRow, hj, ↓reduceIte]
      have hne : (x j).1 ≠ 1 := fun h => hj (hmem.mp h)
      rcases hxj : x j with ⟨a, _⟩; rw [hxj] at hne; fin_cases a <;> simp_all
  · have hmem : (x j).2 = 1 ↔ j = k₂ := by simpa using Finset.ext_iff.mp hk₂ j
    by_cases hj : j = k₂
    · subst hj; simp only [basisRow, ↓reduceIte]; exact hmem.mpr rfl
    · simp only [basisRow, hj, ↓reduceIte]
      have hne : (x j).2 ≠ 1 := fun h => hj (hmem.mp h)
      rcases hxj : x j with ⟨_, b⟩; rw [hxj] at hne; fin_cases b <;> simp_all

private lemma phiMat_zero_zero_eq (b : Fin 2 × Fin 2) :
    phiMat (0, 0) b = if b = (0, 0) then 1 else 0 := by
  rcases b with ⟨b₁, b₂⟩; fin_cases b₁ <;> fin_cases b₂ <;> simp [phiMat_def]

private lemma phiMat_one_one_eq (b : Fin 2 × Fin 2) :
    phiMat (1, 1) b = if b = (1, 1) then 1 else 0 := by
  rcases b with ⟨b₁, b₂⟩; fin_cases b₁ <;> fin_cases b₂ <;> simp [phiMat_def]

private lemma neg_inv_sqrt_two_mul_self_add_neg :
    -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) +
      -((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) = -1 := by
  rw [← neg_add, inv_sqrt_two_sq_add]

private lemma phiMat_off_pair_sum (u v : Fin 2 × Fin 2) :
    phiMat (1, 0) u * phiMat (0, 1) v + phiMat (1, 0) v * phiMat (0, 1) u =
      if u = (0, 1) ∧ v = (0, 1) then 1
      else if u = (1, 0) ∧ v = (1, 0) then -1
      else 0 := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
    simp only [phiMat_def, Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero,
      neg_mul, inv_sqrt_two_sq_add, add_neg_cancel, neg_add_cancel,
      neg_inv_sqrt_two_mul_self_add_neg]

private lemma filter_two_iff_vals {n : ℕ} {y : Fin n → Fin 2 × Fin 2} {k l : Fin n}
    (hkl : k ≠ l) (hS : (Finset.univ.filter fun j => y j ≠ (0, 0)) = {k, l})
    (v : Fin 2 × Fin 2) (hv : v ≠ (0, 0)) :
    ((Finset.univ.filter fun j => y j = v).card = 2 ∧ ∀ j, y j = v ∨ y j = (0, 0)) ↔
      (y k = v ∧ y l = v) := by
  have hy0 : ∀ j, j ≠ k → j ≠ l → y j = (0, 0) := fun j hjk hjl => by
    by_contra hne
    have : j ∈ ({k, l} : Finset (Fin n)) := hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hjk hjl
  have hkS : y k ≠ (0, 0) :=
    (Finset.mem_filter.mp (by rw [hS]; simp : k ∈ Finset.univ.filter fun j => y j ≠ (0, 0))).2
  have hlS : y l ≠ (0, 0) :=
    (Finset.mem_filter.mp (by rw [hS]; simp : l ∈ Finset.univ.filter fun j => y j ≠ (0, 0))).2
  constructor
  · intro h; exact ⟨(h.2 k).resolve_right hkS, (h.2 l).resolve_right hlS⟩
  · rintro ⟨hyk, hyl⟩
    refine ⟨?_, fun j => ?_⟩
    · have hf : (Finset.univ.filter fun j => y j = v) = {k, l} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hjk : j = k
        · subst hjk; simp [hyk]
        · by_cases hjl : j = l
          · subst hjl; simp [hyl]
          · simp [hjk, hjl, hy0 j hjk hjl, hv.symm]
      rw [hf, Finset.card_pair hkl]
    · by_cases hjk : j = k
      · exact Or.inl (hjk ▸ hyk)
      · by_cases hjl : j = l
        · exact Or.inl (hjl ▸ hyl)
        · exact Or.inr (hy0 j hjk hjl)

private lemma sum_basisRow_phiMat_eq {n : ℕ} (y : Fin n → Fin 2 × Fin 2) :
    (∑ x : Fin n → Fin 2 × Fin 2, deLeftCheck x * ∏ j : Fin n, phiMat (x j) (y j)) =
      ∑ p : Fin n × Fin n, ∏ j : Fin n, phiMat (basisRow p.1 p.2 j) (y j) := by
  symm
  refine Finset.sum_of_injOn (fun p : Fin n × Fin n => basisRow p.1 p.2)
    (fun _ _ _ _ h => basisRow_injective h) (fun _ _ => Finset.mem_univ _)
    (fun x _ hx => by
      by_contra hne
      have hdl : deLeftCheck x ≠ 0 := fun h0 => hne (by simp [h0])
      obtain ⟨k₁, k₂, rfl⟩ := exists_basisRow_of_deLeftCheck_ne_zero hdl
      exact hx ⟨(k₁, k₂), Finset.mem_univ _, rfl⟩)
    (fun p _ => by rw [deLeftCheck_basisRow, one_mul])

private lemma filter_eq_support {n : ℕ} {y : Fin n → Fin 2 × Fin 2} {v : Fin 2 × Fin 2}
    (hv : v ≠ (0, 0)) (hall : ∀ j, y j = v ∨ y j = (0, 0)) :
    (Finset.univ.filter fun j => y j = v) = (Finset.univ.filter fun j => y j ≠ (0, 0)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hj => hj ▸ hv, fun hj => (hall j).resolve_right hj⟩

private lemma hatLeftCheck_phi_card_one {n : ℕ} {y : Fin n → Fin 2 × Fin 2}
    (hS1 : (Finset.univ.filter fun j => y j ≠ (0, 0)).card = 1) :
    hatLeftCheck y =
      ∑ p : Fin n × Fin n, ∏ j : Fin n, phiMat (basisRow p.1 p.2 j) (y j) := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hS1
  have hy0 : ∀ j : Fin n, j ≠ k → y j = (0, 0) := fun j hjk => by
    by_contra hne
    exact hjk (Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  have hkS : y k ≠ (0, 0) :=
    (Finset.mem_filter.mp (by rw [hk]; simp : k ∈ Finset.univ.filter fun j => y j ≠ (0, 0))).2
  have hrhs : (∑ p : Fin n × Fin n, ∏ j : Fin n, phiMat (basisRow p.1 p.2 j) (y j)) =
      if y k = (1, 1) then 1 else 0 := by
    rw [Finset.sum_eq_single (k, k)]
    · rw [Finset.prod_eq_single k]
      · simp [basisRow, phiMat_one_one_eq]
      · intro j _ hjk; simp [basisRow, hjk, hy0 j hjk, phiMat_zero_zero_eq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨k₁, k₂⟩ _ hne
      by_cases hk1 : k = k₁
      · subst hk1; have hk2 : k₂ ≠ k := fun h => hne (Prod.ext rfl h)
        exact Finset.prod_eq_zero (Finset.mem_univ k₂)
          (by simp [basisRow, hk2, hy0 k₂ hk2, phiMat_def])
      · by_cases hk2 : k = k₂
        · subst hk2
          exact Finset.prod_eq_zero (Finset.mem_univ k₁)
            (by simp [basisRow, Ne.symm hk1, hy0 k₁ (Ne.symm hk1), phiMat_def])
        · exact Finset.prod_eq_zero (Finset.mem_univ k)
            (by simp [basisRow, hk1, hk2, phiMat_zero_zero_eq, hkS])
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs, hatLeftCheck_def]
  have hno2 : ∀ v : Fin 2 × Fin 2, v ≠ (0, 0) →
      ¬ ((Finset.univ.filter fun j => y j = v).card = 2 ∧ ∀ j, y j = v ∨ y j = (0, 0)) :=
    fun v hv h => by rw [filter_eq_support hv h.2] at h; omega
  by_cases hyk : y k = (1, 1)
  · have hall : ∀ j, y j = (1, 1) ∨ y j = (0, 0) :=
      fun j => if hjk : j = k then Or.inl (hjk ▸ hyk) else Or.inr (hy0 j hjk)
    have hc1 : (Finset.univ.filter fun j => y j = (1, 1)).card = 1 := by
      rw [filter_eq_support (by decide) hall]; exact hS1
    simp [hyk, hc1, hall]
  · have hc1 : ¬ ((Finset.univ.filter fun j => y j = (1, 1)).card = 1 ∧
        ∀ j, y j = (1, 1) ∨ y j = (0, 0)) := fun h => (h.2 k).elim hyk hkS
    simp [hyk, hc1, hno2 (0, 1) (by decide), hno2 (1, 0) (by decide)]

private lemma hatLeftCheck_phi_card_two {n : ℕ} {y : Fin n → Fin 2 × Fin 2}
    (hS2 : (Finset.univ.filter fun j => y j ≠ (0, 0)).card = 2) :
    hatLeftCheck y =
      ∑ p : Fin n × Fin n, ∏ j : Fin n, phiMat (basisRow p.1 p.2 j) (y j) := by
  obtain ⟨k, l, hkl, hSkl⟩ := Finset.card_eq_two.mp hS2
  have hy0 : ∀ j : Fin n, j ≠ k → j ≠ l → y j = (0, 0) := fun j hjk hjl => by
    by_contra hne
    have : j ∈ ({k, l} : Finset (Fin n)) := hSkl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hjk hjl
  have hpair : ∀ a b : Fin n, a ≠ b → ({a, b} : Finset (Fin n)) = {k, l} →
      (∏ j : Fin n, phiMat (basisRow a b j) (y j)) =
        phiMat (1, 0) (y a) * phiMat (0, 1) (y b) := fun a b hab hset => by
    rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
    · rw [Finset.prod_pair hab]; simp [basisRow, hab, Ne.symm hab]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hjnot : j ∉ ({k, l} : Finset (Fin n)) := by rw [← hset]; simp [hj.1, hj.2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      simp [basisRow, hj.1, hj.2, hy0 j hjnot.1 hjnot.2, phiMat_zero_zero_eq]
  have hrhs : (∑ p : Fin n × Fin n, ∏ j : Fin n, phiMat (basisRow p.1 p.2 j) (y j)) =
      phiMat (1, 0) (y k) * phiMat (0, 1) (y l) +
      phiMat (1, 0) (y l) * phiMat (0, 1) (y k) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({(k, l), (l, k)} : Finset (Fin n × Fin n)))]
    · rw [Finset.sum_pair (by intro h; exact hkl (congrArg Prod.fst h)),
        hpair k l hkl rfl, hpair l k (Ne.symm hkl) (Finset.pair_comm l k)]
    · rintro ⟨k₁, k₂⟩ _ hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hmem
      by_cases hk : k ≠ k₁ ∧ k ≠ k₂
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (by
          have hkS : y k ≠ (0, 0) :=
            (Finset.mem_filter.mp (hSkl ▸ by simp : k ∈ Finset.univ.filter fun j => y j ≠ (0, 0))).2
          simp [basisRow, hk.1, hk.2, phiMat_zero_zero_eq, hkS])
      · by_cases hl : l ≠ k₁ ∧ l ≠ k₂
        · exact Finset.prod_eq_zero (Finset.mem_univ l) (by
            have hlS : y l ≠ (0, 0) :=
              (Finset.mem_filter.mp
                (hSkl ▸ by simp : l ∈ Finset.univ.filter fun j => y j ≠ (0, 0))).2
            simp [basisRow, hl.1, hl.2, phiMat_zero_zero_eq, hlS])
        · exfalso; push Not at hk hl
          by_cases h1 : k = k₁
          · exact hmem.1 ⟨h1.symm, (hl fun hlk => hkl (h1.trans hlk.symm)).symm⟩
          · exact hmem.2 ⟨(by by_contra hlk; exact hkl ((hk h1).trans (hl (Ne.symm hlk)).symm)),
              (hk h1).symm⟩
  rw [hrhs, phiMat_off_pair_sum, hatLeftCheck_def]
  have hc1 : ¬ ((Finset.univ.filter fun j => y j = (1, 1)).card = 1 ∧
      ∀ j, y j = (1, 1) ∨ y j = (0, 0)) := fun h => by
    rw [filter_eq_support (by decide) h.2] at h; omega
  simp only [hc1, ↓reduceIte, filter_two_iff_vals hkl hSkl (0, 1) (by decide),
    filter_two_iff_vals hkl hSkl (1, 0) (by decide)]

/-- Exact evaluation of the $\boldsymbol{\Phi}$-transformed left check node function. -/
theorem hatLeftCheck_eq_phi_transform {n : ℕ} (y : Fin n → Fin 2 × Fin 2) :
    hatLeftCheck y =
      ∑ x : Fin n → Fin 2 × Fin 2, deLeftCheck x * ∏ j : Fin n, phiMat (x j) (y j) := by
  rw [sum_basisRow_phiMat_eq]
  by_cases hS1 : (Finset.univ.filter fun j => y j ≠ (0, 0)).card = 1
  · exact hatLeftCheck_phi_card_one hS1
  · by_cases hS2 : (Finset.univ.filter fun j => y j ≠ (0, 0)).card = 2
    · exact hatLeftCheck_phi_card_two hS2
    · have hS03 : (Finset.univ.filter fun j => y j ≠ (0, 0)).card = 0 ∨
          3 ≤ (Finset.univ.filter fun j => y j ≠ (0, 0)).card := by omega
      have hrhs : (∑ p : Fin n × Fin n, ∏ j : Fin n, phiMat (basisRow p.1 p.2 j) (y j)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        rcases hS03 with hS0 | hS3
        · have hy0 : ∀ j, y j = (0, 0) := fun j => by
            by_contra hne
            exact absurd (Finset.card_eq_zero.mp hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hne⟩) (Finset.notMem_empty j)
          refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
          by_cases h12 : p.1 = p.2 <;> simp [basisRow, h12, hy0, phiMat_def]
        · obtain ⟨j, hjS, hjnot⟩ := Finset.not_subset.mp (fun h => by
            have := (Finset.card_le_card h).trans Finset.card_le_two
            omega : ¬ (Finset.univ.filter fun j => y j ≠ (0, 0)) ⊆ {p.1, p.2})
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
          exact Finset.prod_eq_zero (Finset.mem_univ j)
            (by simp [basisRow, hjnot.1, hjnot.2, phiMat_zero_zero_eq,
              (Finset.mem_filter.mp hjS).2])
      rw [hrhs, hatLeftCheck_def]
      have hbad : ∀ v : Fin 2 × Fin 2, v ≠ (0, 0) → ∀ m : ℕ, (m = 1 ∨ m = 2) →
          ¬ ((Finset.univ.filter fun j => y j = v).card = m ∧ ∀ j, y j = v ∨ y j = (0, 0)) :=
        fun v hv m hm h => by rw [filter_eq_support hv h.2] at h; omega
      simp [hbad (1, 1) (by decide) 1 (Or.inl rfl), hbad (0, 1) (by decide) 2 (Or.inr rfl),
        hbad (1, 0) (by decide) 2 (Or.inr rfl)]

/-- Exact evaluation of the $\boldsymbol{\Phi}$-transformed right check node function. -/
theorem hatRightCheck_eq_phi_transform {n : ℕ} (y : Fin n → Fin 2 × Fin 2) :
    hatRightCheck y =
      ∑ x : Fin n → Fin 2 × Fin 2, deRightCheck x * ∏ i : Fin n, phiMat (x i) (y i) := by
  have hde : ∀ x : Fin n → Fin 2 × Fin 2, deRightCheck x = deLeftCheck x := fun x => by
    rw [deRightCheck_def, deLeftCheck_def, rightCheck_eq_leftCheck, rightCheck_eq_leftCheck]
  simp_rw [hde]
  exact hatLeftCheck_eq_phi_transform y

/-- Global function $g_{\widehat{\mathsf{N}}_c}(\hat{\mathbf{x}})$ of the transformed NFG
$\widehat{\mathsf{N}}_c(\boldsymbol{\theta})$. -/
def hatNfgGlobal {n : ℕ} (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → Fin n → Fin 2 × Fin 2) : ℂ :=
  (∏ i : Fin n, hatLeftCheck (x i)) *
  (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (x i j)) *
  (∏ j : Fin n, hatRightCheck (fun i => x i j))

lemma hatNfgGlobal_def {n : ℕ} (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → Fin n → Fin 2 × Fin 2) :
    hatNfgGlobal c θ x =
      (∏ i : Fin n, hatLeftCheck (x i)) *
      (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (x i j)) *
      (∏ j : Fin n, hatRightCheck (fun i => x i j)) := by rfl

/-- Partition sum $Z(\widehat{\mathsf{N}}_c(\boldsymbol{\theta}))$ of the transformed NFG. -/
def hatNfgPartitionSum {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ x : Fin n → Fin n → Fin 2 × Fin 2, hatNfgGlobal c θ x

lemma hatNfgPartitionSum_def {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    hatNfgPartitionSum c θ = ∑ x : Fin n → Fin n → Fin 2 × Fin 2, hatNfgGlobal c θ x := by rfl

private lemma prod_prod_sum_eq {n : ℕ} (F : Fin n → Fin n → Fin 2 × Fin 2 → ℂ) :
    (∏ i : Fin n, ∏ j : Fin n, ∑ z : Fin 2 × Fin 2, F i j z) =
      ∑ z : Fin n → Fin n → Fin 2 × Fin 2, ∏ i : Fin n, ∏ j : Fin n, F i j (z i j) := by
  have hrow : ∀ i : Fin n, (∏ j : Fin n, ∑ z : Fin 2 × Fin 2, F i j z) =
      ∑ row : Fin n → Fin 2 × Fin 2, ∏ j : Fin n, F i j (row j) :=
    fun i => Fintype.prod_sum fun j z => F i j z
  simp_rw [hrow]
  exact Fintype.prod_sum fun (i : Fin n) (row : Fin n → Fin 2 × Fin 2) => ∏ j : Fin n, F i j (row j)

/-- Partition-sum invariance under the $\boldsymbol{\Phi}$ NFG transform:
$Z(\widehat{\mathsf{N}}_c(\boldsymbol{\theta})) =
Z(\widetilde{\mathsf{N}}_c(\boldsymbol{\theta}))$. -/
theorem hatNfgPartitionSum_eq_nfgDoubleCoverPartitionSum {n : ℕ}
    (c : Fin n → Fin n → Bool) (θ : Matrix (Fin n) (Fin n) ℂ) :
    hatNfgPartitionSum c θ = nfgDoubleCoverPartitionSum c θ := by
  symm; rw [nfgDoubleCoverPartitionSum_def, hatNfgPartitionSum_def]
  have hedge : ∀ xL xR : Fin n → Fin n → Fin 2 × Fin 2,
      (∏ i : Fin n, ∏ j : Fin n, doubleCoverEdgeWeight (c i j) (θ i j) (xL i j) (xR i j)) =
      ∑ z : Fin n → Fin n → Fin 2 × Fin 2,
        (∏ i : Fin n, ∏ j : Fin n, phiMat (xL i j) (z i j)) *
        (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (z i j)) *
        (∏ i : Fin n, ∏ j : Fin n, phiMat (xR i j) (z i j)) := fun xL xR => by
    simp_rw [doubleCoverEdgeWeight_eq_sum_phi]
    rw [prod_prod_sum_eq]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.prod_mul_distrib]
  have hterm : ∀ xL xR : Fin n → Fin n → Fin 2 × Fin 2,
      nfgDoubleCoverGlobal c θ xL xR =
      ∑ z : Fin n → Fin n → Fin 2 × Fin 2,
        ((∏ i : Fin n, deLeftCheck (xL i)) *
          (∏ i : Fin n, ∏ j : Fin n, phiMat (xL i j) (z i j))) *
        (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (z i j)) *
        ((∏ j : Fin n, deRightCheck (fun i => xR i j)) *
          (∏ i : Fin n, ∏ j : Fin n, phiMat (xR i j) (z i j))) := fun xL xR => by
    rw [nfgDoubleCoverGlobal_def, hedge, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hterm]
  have hswapR : ∀ xL : Fin n → Fin n → Fin 2 × Fin 2,
      (∑ xR : Fin n → Fin n → Fin 2 × Fin 2, ∑ z : Fin n → Fin n → Fin 2 × Fin 2,
        ((∏ i : Fin n, deLeftCheck (xL i)) *
          (∏ i : Fin n, ∏ j : Fin n, phiMat (xL i j) (z i j))) *
        (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (z i j)) *
        ((∏ j : Fin n, deRightCheck (fun i => xR i j)) *
          (∏ i : Fin n, ∏ j : Fin n, phiMat (xR i j) (z i j)))) =
      ∑ z : Fin n → Fin n → Fin 2 × Fin 2,
        ((∏ i : Fin n, deLeftCheck (xL i)) *
          (∏ i : Fin n, ∏ j : Fin n, phiMat (xL i j) (z i j))) *
        (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (z i j)) *
        (∑ xR : Fin n → Fin n → Fin 2 × Fin 2,
          (∏ j : Fin n, deRightCheck (fun i => xR i j)) *
          (∏ i : Fin n, ∏ j : Fin n, phiMat (xR i j) (z i j))) := fun xL => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hswapR]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, hatNfgGlobal_def]
  have hL :
      (∑ xL : Fin n → Fin n → Fin 2 × Fin 2,
        (∏ i : Fin n, deLeftCheck (xL i)) *
        (∏ i : Fin n, ∏ j : Fin n, phiMat (xL i j) (z i j))) =
      ∏ i : Fin n, hatLeftCheck (z i) := by
    simp_rw [← Finset.prod_mul_distrib, hatLeftCheck_eq_phi_transform]
    exact (Fintype.prod_sum fun (i : Fin n) (row : Fin n → Fin 2 × Fin 2) =>
      deLeftCheck row * ∏ j : Fin n, phiMat (row j) (z i j)).symm
  have hR :
      (∑ xR : Fin n → Fin n → Fin 2 × Fin 2,
        (∏ j : Fin n, deRightCheck (fun i => xR i j)) *
        (∏ i : Fin n, ∏ j : Fin n, phiMat (xR i j) (z i j))) =
      ∏ j : Fin n, hatRightCheck (fun i => z i j) := by
    let eT : (Fin n → Fin n → Fin 2 × Fin 2) ≃ (Fin n → Fin n → Fin 2 × Fin 2) :=
      { toFun := fun M j i => M i j, invFun := fun M i j => M j i,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hswap : ∀ xR : Fin n → Fin n → Fin 2 × Fin 2,
        (∏ i : Fin n, ∏ j : Fin n, phiMat (xR i j) (z i j)) =
        ∏ j : Fin n, ∏ i : Fin n, phiMat (xR i j) (z i j) := fun _ => Finset.prod_comm
    simp_rw [hswap, ← Finset.prod_mul_distrib]
    trans ∑ y : Fin n → Fin n → Fin 2 × Fin 2,
        ∏ j : Fin n, deRightCheck (y j) * ∏ i : Fin n, phiMat (y j i) (z i j)
    · exact (Fintype.sum_equiv eT.symm _ _ fun _ => rfl).symm
    · simp_rw [hatRightCheck_eq_phi_transform]
      exact (Fintype.prod_sum fun (j : Fin n) (col : Fin n → Fin 2 × Fin 2) =>
        deRightCheck col * ∏ i : Fin n, phiMat (col i) (z i j)).symm
  rw [hL, hR]

/-! ### Valid Configurations, Vertex Classification, and Double-Sum Formula -/

/-- Validity predicate for configurations in $\mathcal{C}(\widehat{\mathcal{N}}_2)$: every left
and right transformed check node is nonzero (independent of crossing pattern). -/
def IsValidHatConfig {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) : Prop :=
  (∀ i : Fin n, hatLeftCheck (x i) ≠ 0) ∧ (∀ j : Fin n, hatRightCheck (fun i => x i j) ≠ 0)

lemma isValidHatConfig_def {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) :
    IsValidHatConfig x ↔
      (∀ i : Fin n, hatLeftCheck (x i) ≠ 0) ∧
      (∀ j : Fin n, hatRightCheck (fun i => x i j) ≠ 0) := by rfl

/-- Finite set $\mathcal{C}(\widehat{\mathcal{N}}_2)$ of all valid configurations. -/
noncomputable def validHatConfigs (n : ℕ) : Finset (Fin n → Fin n → Fin 2 × Fin 2) := by
  classical exact Finset.univ.filter IsValidHatConfig

@[simp]
lemma mem_validHatConfigs {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2} :
    x ∈ validHatConfigs n ↔ IsValidHatConfig x := by
  classical simp [validHatConfigs]

/-- Local three-case profile at a single vertex of $\widehat{\mathsf{N}}(\boldsymbol{\theta})$:
one `(1,1)`-edge, or two `(0,1)`-edges, or two `(1,0)`-edges, with all other edges `(0,0)`. -/
def IsValidVertexProfile {n : ℕ} (v : Fin n → Fin 2 × Fin 2) : Prop :=
  ((Finset.univ.filter fun k => v k = (1, 1)).card = 1 ∧ ∀ k, v k = (1, 1) ∨ v k = (0, 0)) ∨
  ((Finset.univ.filter fun k => v k = (0, 1)).card = 2 ∧ ∀ k, v k = (0, 1) ∨ v k = (0, 0)) ∨
  ((Finset.univ.filter fun k => v k = (1, 0)).card = 2 ∧ ∀ k, v k = (1, 0) ∨ v k = (0, 0))

lemma hatLeftCheck_ne_zero_iff {n : ℕ} (v : Fin n → Fin 2 × Fin 2) :
    hatLeftCheck v ≠ 0 ↔ IsValidVertexProfile v := by
  rw [hatLeftCheck_def, IsValidVertexProfile]
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => Or.inl h1, fun _ => one_ne_zero⟩
  · exact ⟨fun _ => Or.inr (Or.inl h2), fun _ => one_ne_zero⟩
  · exact ⟨fun _ => Or.inr (Or.inr h3), fun _ => neg_ne_zero.mpr one_ne_zero⟩
  · exact ⟨fun h => absurd rfl h, fun h => by rcases h with h | h | h <;> contradiction⟩

/-- Three-case classification at every left vertex of a valid configuration. -/
theorem IsValidHatConfig.left_vertex_cases {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) (i : Fin n) : IsValidVertexProfile (x i) :=
  (hatLeftCheck_ne_zero_iff (x i)).mp (hx.1 i)

/-- Three-case classification at every right vertex of a valid configuration. -/
theorem IsValidHatConfig.right_vertex_cases {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) (j : Fin n) : IsValidVertexProfile (fun i => x i j) :=
  (hatLeftCheck_ne_zero_iff (fun i => x i j)).mp (hx.2 j)

/-- Bipartite subgraph of edges assigned a given label `val : Fin 2 × Fin 2` in `x`. -/
def hatConfigColorGraph {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) (val : Fin 2 × Fin 2) :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => x i j = val
    | Sum.inr j, Sum.inl i => x i j = val
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨fun u h => by rcases u with a | a <;> exact h⟩

private lemma colorGraph_degree_inl {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2)
    (val : Fin 2 × Fin 2) (i : Fin n) [DecidableRel (hatConfigColorGraph x val).Adj] :
    (hatConfigColorGraph x val).degree (Sum.inl i) =
      (Finset.univ.filter fun j : Fin n => x i j = val).card := by
  rw [SimpleGraph.degree]; symm
  refine Finset.card_bij (fun j _ => Sum.inr j)
    (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h => Sum.inr.inj h) ?_
  rintro (a | j) hw
  · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩, rfl⟩

private lemma colorGraph_degree_inr {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2)
    (val : Fin 2 × Fin 2) (j : Fin n) [DecidableRel (hatConfigColorGraph x val).Adj] :
    (hatConfigColorGraph x val).degree (Sum.inr j) =
      (Finset.univ.filter fun i : Fin n => x i j = val).card := by
  rw [SimpleGraph.degree]; symm
  refine Finset.card_bij (fun i _ => Sum.inl i)
    (fun i hi => (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h => Sum.inl.inj h) ?_
  rintro (i | b) hw
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩, rfl⟩
  · exact False.elim ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)

private lemma profile_card_eq_two_of_mem {n : ℕ} {v : Fin n → Fin 2 × Fin 2}
    (hv : IsValidVertexProfile v) {val : Fin 2 × Fin 2}
    (hval : val = (0, 1) ∨ val = (1, 0)) {k₀ : Fin n} (hk₀ : v k₀ = val) :
    (Finset.univ.filter fun k : Fin n => v k = val).card = 2 := by
  rcases hv with ⟨_, hall⟩ | ⟨hcard, hall⟩ | ⟨hcard, hall⟩
  · exfalso; rcases hall k₀ with h | h <;> rcases hval with rfl | rfl <;> simp_all
  · rcases hval with rfl | rfl
    · exact hcard
    · exfalso; rcases hall k₀ with h | h <;> simp_all
  · rcases hval with rfl | rfl
    · exfalso; rcases hall k₀ with h | h <;> simp_all
    · exact hcard

/-- In a valid configuration, every vertex incident to a `(0,1)`-edge or `(1,0)`-edge has degree
`2` in that color subgraph (so each nontrivial component is a simple cycle). -/
theorem IsValidHatConfig.colorGraph_degree_eq_two {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) {val : Fin 2 × Fin 2}
    (hval : val = (0, 1) ∨ val = (1, 0)) (u : Fin n ⊕ Fin n)
    [DecidableRel (hatConfigColorGraph x val).Adj]
    (hinc : ∃ w, (hatConfigColorGraph x val).Adj u w) :
    (hatConfigColorGraph x val).degree u = 2 := by
  rcases u with i | j
  · rw [colorGraph_degree_inl]; obtain ⟨a | j₀, hj₀⟩ := hinc
    · exact False.elim hj₀
    · exact profile_card_eq_two_of_mem (hx.left_vertex_cases i) hval hj₀
  · rw [colorGraph_degree_inr]; obtain ⟨i₀ | b, hi₀⟩ := hinc
    · exact profile_card_eq_two_of_mem (hx.right_vertex_cases j) hval hi₀
    · exact False.elim hi₀

lemma hatNfgGlobal_eq_zero_of_not_valid {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : ¬ IsValidHatConfig x) : hatNfgGlobal c θ x = 0 := by
  rw [hatNfgGlobal_def]; rw [isValidHatConfig_def] at hx; push Not at hx
  by_cases hL : ∃ i, hatLeftCheck (x i) = 0
  · obtain ⟨i, hi⟩ := hL
    have hp : (∏ i' : Fin n, hatLeftCheck (x i')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp [hp]
  · push Not at hL
    obtain ⟨j, hj⟩ := hx hL
    have hp : (∏ j' : Fin n, hatRightCheck (fun i => x i j')) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    simp [hp]

lemma hatNfgPartitionSum_eq_sum_valid {n : ℕ} (c : Fin n → Fin n → Bool)
    (θ : Matrix (Fin n) (Fin n) ℂ) :
    hatNfgPartitionSum c θ = ∑ x ∈ validHatConfigs n, hatNfgGlobal c θ x := by
  rw [hatNfgPartitionSum_def]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    hatNfgGlobal_eq_zero_of_not_valid c θ (mem_validHatConfigs.not.mp hx)

/-- Exchange of summation order over $2$-covers and valid configurations (complex form). -/
theorem sum_hatNfgPartitionSum_mul_conj_eq {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    (∑ c : Fin n → Fin n → Bool,
      hatNfgPartitionSum c θ * star (hatNfgPartitionSum c θ)) =
    ∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
      ∑ c : Fin n → Fin n → Bool,
        hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂) := by
  have h1 : ∀ c : Fin n → Fin n → Bool,
      hatNfgPartitionSum c θ * star (hatNfgPartitionSum c θ) =
      ∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
        hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂) := fun c => by
    rw [hatNfgPartitionSum_eq_sum_valid, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Double-sum formula for $Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}))$. -/
theorem denfgBethe2PartitionSumSq_eq_double_sum {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    denfgBethe2PartitionSumSq θ =
      ((2 : ℝ)⁻¹) ^ (n ^ 2) *
        (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
          ∑ c : Fin n → Fin n → Bool,
            hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂)).re := by
  rw [denfgBethe2PartitionSumSq_def]; congr 1
  rw [← Complex.re_sum, ← sum_hatNfgPartitionSum_mul_conj_eq]; congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [denfgDoubleCoverPartitionSum_eq_mul_conj, hatNfgPartitionSum_eq_nfgDoubleCoverPartitionSum]

/-! ### Explicit $n = 5$ Valid Configuration Example -/

/-- Compatibility relation between a configuration `x` and a pair of permutations
$(\sigma_1, \sigma_2) \in \mathcal{S}_n \times \mathcal{S}_n$: `(1,1)`-edges correspond to shared
edges $j = \sigma_1(i) = \sigma_2(i)$ and non-`(0,0)` edges correspond to the union of the graphs
of $\sigma_1$ and $\sigma_2$. -/
def MatchesPermPair {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n,
    (x i j = (1, 1) ↔ j = σ₁ i ∧ j = σ₂ i) ∧
    (x i j ≠ (0, 0) ↔ j = σ₁ i ∨ j = σ₂ i)

lemma matchesPermPair_def {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    MatchesPermPair x σ₁ σ₂ ↔
      ∀ i j : Fin n,
        (x i j = (1, 1) ↔ j = σ₁ i ∧ j = σ₂ i) ∧
        (x i j ≠ (0, 0) ↔ j = σ₁ i ∨ j = σ₂ i) := by rfl

/-- Finite set of permutation pairs $(\sigma_1, \sigma_2) \in \mathcal{S}_n \times \mathcal{S}_n$
compatible with configuration `x`. -/
noncomputable def matchingPermPairs {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) :
    Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter fun p => MatchesPermPair x p.1 p.2

@[simp]
lemma mem_matchingPermPairs {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)} :
    p ∈ matchingPermPairs x ↔ MatchesPermPair x p.1 p.2 := by
  classical simp [matchingPermPairs]

/-- Explicit $n = 5$ valid configuration with a `(1,1)`-edge at `(0,0)`, a `(0,1)`-cycle on
`{1,2} × {1,2}`, and a `(1,0)`-cycle on `{3,4} × {3,4}`. -/
def exampleFiveConfig : Fin 5 → Fin 5 → Fin 2 × Fin 2 := fun i j =>
  if i = 0 ∧ j = 0 then (1, 1)
  else if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then (0, 1)
  else if (i = 3 ∨ i = 4) ∧ (j = 3 ∨ j = 4) then (1, 0)
  else (0, 0)

lemma exampleFiveConfig_def (i j : Fin 5) :
    exampleFiveConfig i j =
      if i = 0 ∧ j = 0 then (1, 1)
      else if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then (0, 1)
      else if (i = 3 ∨ i = 4) ∧ (j = 3 ∨ j = 4) then (1, 0)
      else (0, 0) := by rfl

/-- The explicit $n = 5$ configuration is valid in $\mathcal{C}(\widehat{\mathcal{N}}_2)$. -/
theorem exampleFiveConfig_isValid : IsValidHatConfig exampleFiveConfig := by
  rw [isValidHatConfig_def]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hatLeftCheck_ne_zero_iff, IsValidVertexProfile]
    fin_cases i
    · left; exact ⟨by decide, fun j => by fin_cases j <;> decide⟩
    · right; left; exact ⟨by decide, fun j => by fin_cases j <;> decide⟩
    · right; left; exact ⟨by decide, fun j => by fin_cases j <;> decide⟩
    · right; right; exact ⟨by decide, fun j => by fin_cases j <;> decide⟩
    · right; right; exact ⟨by decide, fun j => by fin_cases j <;> decide⟩
  · rw [hatRightCheck_def, hatLeftCheck_ne_zero_iff, IsValidVertexProfile]
    fin_cases j
    · left; exact ⟨by decide, fun i => by fin_cases i <;> decide⟩
    · right; left; exact ⟨by decide, fun i => by fin_cases i <;> decide⟩
    · right; left; exact ⟨by decide, fun i => by fin_cases i <;> decide⟩
    · right; right; exact ⟨by decide, fun i => by fin_cases i <;> decide⟩
    · right; right; exact ⟨by decide, fun i => by fin_cases i <;> decide⟩

private lemma block_pair_cases {σ₁ σ₂ : Equiv.Perm (Fin 5)} {a b : Fin 5} (hab : a ≠ b)
    (haa : a = σ₁ a ∨ a = σ₂ a) (hab' : b = σ₁ a ∨ b = σ₂ a)
    (hba : a = σ₁ b ∨ a = σ₂ b) (hbb : b = σ₁ b ∨ b = σ₂ b) :
    ((σ₁ a = a ∧ σ₁ b = b) ∧ (σ₂ a = b ∧ σ₂ b = a)) ∨
    ((σ₁ a = b ∧ σ₁ b = a) ∧ (σ₂ a = a ∧ σ₂ b = b)) := by
  have h1 : σ₁ a = a ∨ σ₁ a = b := haa.elim (fun h => Or.inl h.symm) fun h1 =>
    hab'.elim (fun h => Or.inr h.symm) fun h2 => absurd (h1.trans h2.symm) hab
  rcases h1 with ha1 | ha1
  · have ha2 : σ₂ a = b := (hab'.resolve_left fun h => hab.symm (h.trans ha1)).symm
    have hb2 : σ₂ b = a :=
      (hba.resolve_left fun h => hab (σ₁.injective (ha1.trans h))).symm
    have hb1 : σ₁ b = b := (hbb.resolve_right fun h => hab.symm (h.trans hb2)).symm
    exact Or.inl ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
  · have ha2 : σ₂ a = a := (haa.resolve_left fun h => hab (h.trans ha1)).symm
    have hb2 : σ₂ b = b :=
      (hbb.resolve_left fun h => hab (σ₁.injective (ha1.trans h))).symm
    have hb1 : σ₁ b = a := (hba.resolve_right fun h => hab (h.trans hb2)).symm
    exact Or.inr ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩

private def exampleFivePermSet : Finset (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5)) :=
  { (1, Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4),
    (Equiv.swap (1 : Fin 5) 2, Equiv.swap 3 4),
    (Equiv.swap (3 : Fin 5) 4, Equiv.swap 1 2),
    (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4, 1) }

private lemma perm_fin5_eq_of_vals {σ τ : Equiv.Perm (Fin 5)}
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2) (h3 : σ 3 = τ 3) (h4 : σ 4 = τ 4) :
    σ = τ := by
  refine Equiv.ext fun k => ?_
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma matches_exampleFive_iff (σ₁ σ₂ : Equiv.Perm (Fin 5)) :
    MatchesPermPair exampleFiveConfig σ₁ σ₂ ↔ (σ₁, σ₂) ∈ exampleFivePermSet := by
  constructor
  · intro h
    have h0 := (h 0 0).1.mp (by decide)
    have h0₁ : σ₁ 0 = 0 := h0.1.symm
    have h0₂ : σ₂ 0 = 0 := h0.2.symm
    have h12 := block_pair_cases (by decide : (1 : Fin 5) ≠ 2) ((h 1 1).2.mp (by decide))
      ((h 1 2).2.mp (by decide)) ((h 2 1).2.mp (by decide)) ((h 2 2).2.mp (by decide))
    have h34 := block_pair_cases (by decide : (3 : Fin 5) ≠ 4) ((h 3 3).2.mp (by decide))
      ((h 3 4).2.mp (by decide)) ((h 4 3).2.mp (by decide)) ((h 4 4).2.mp (by decide))
    rcases h12 with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ | ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ <;>
      rcases h34 with ⟨⟨a3, a4⟩, ⟨b3, b4⟩⟩ | ⟨⟨a3, a4⟩, ⟨b3, b4⟩⟩
    · have h1 : σ₁ = 1 := perm_fin5_eq_of_vals h0₁ a1 a2 a3 a4
      have h2 : σ₂ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4 :=
        perm_fin5_eq_of_vals (h0₂.trans (by decide)) (b1.trans (by decide))
          (b2.trans (by decide)) (b3.trans (by decide)) (b4.trans (by decide))
      rw [h1, h2]; simp [exampleFivePermSet]
    · have h1 : σ₁ = Equiv.swap 3 4 :=
        perm_fin5_eq_of_vals (h0₁.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)) (a4.trans (by decide))
      have h2 : σ₂ = Equiv.swap 1 2 :=
        perm_fin5_eq_of_vals (h0₂.trans (by decide)) (b1.trans (by decide))
          (b2.trans (by decide)) (b3.trans (by decide)) (b4.trans (by decide))
      rw [h1, h2]; simp [exampleFivePermSet]
    · have h1 : σ₁ = Equiv.swap 1 2 :=
        perm_fin5_eq_of_vals (h0₁.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)) (a4.trans (by decide))
      have h2 : σ₂ = Equiv.swap 3 4 :=
        perm_fin5_eq_of_vals (h0₂.trans (by decide)) (b1.trans (by decide))
          (b2.trans (by decide)) (b3.trans (by decide)) (b4.trans (by decide))
      rw [h1, h2]; simp [exampleFivePermSet]
    · have h1 : σ₁ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4 :=
        perm_fin5_eq_of_vals (h0₁.trans (by decide)) (a1.trans (by decide))
          (a2.trans (by decide)) (a3.trans (by decide)) (a4.trans (by decide))
      have h2 : σ₂ = 1 := perm_fin5_eq_of_vals h0₂ b1 b2 b3 b4
      rw [h1, h2]; simp [exampleFivePermSet]
  · intro hmem
    simp only [exampleFivePermSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (intro i j; fin_cases i <;> fin_cases j <;> decide)

/-- The $n = 5$ valid configuration corresponds to exactly $4 = 2^2$ permutation pairs. -/
theorem exampleFiveConfig_matchingPermPairs_card :
    (matchingPermPairs exampleFiveConfig).card = 4 := by
  have hset : matchingPermPairs exampleFiveConfig = exampleFivePermSet := by
    ext ⟨σ₁, σ₂⟩; rw [mem_matchingPermPairs]; exact matches_exampleFive_iff σ₁ σ₂
  rw [hset]; decide

/-- Every permutation pair matching `exampleFiveConfig` has relative permutation
$\sigma_1 \sigma_2^{-1}$ consisting of $2$ disjoint $2$-cycles on $\{1,2\}$ and $\{3,4\}$. -/
theorem exampleFiveConfig_matchingPermPairs_nontrivialCycleCount
    {σ₁ σ₂ : Equiv.Perm (Fin 5)} (h : MatchesPermPair exampleFiveConfig σ₁ σ₂) :
    σ₁ * σ₂⁻¹ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4 ∧
      nontrivialCycleCount (σ₁ * σ₂⁻¹) = 2 := by
  have hmem := (matches_exampleFive_iff σ₁ σ₂).mp h
  simp only [exampleFivePermSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  have hprod : σ₁ * σ₂⁻¹ = Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4 := by
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (ext k; fin_cases k <;> decide)
  refine ⟨hprod, ?_⟩
  rw [hprod, nontrivialCycleCount_def]
  have hdisj : (Equiv.swap (1 : Fin 5) 2).Disjoint (Equiv.swap 3 4) := fun k => by
    fin_cases k <;> decide
  have hct : (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4).cycleType =
      ↑([Equiv.swap (1 : Fin 5) 2, Equiv.swap 3 4].map (Finset.card ∘ Equiv.Perm.support)) := by
    refine Equiv.Perm.cycleType_eq [Equiv.swap (1 : Fin 5) 2, Equiv.swap 3 4] (by simp) ?_ ?_
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl <;> exact Equiv.Perm.isCycle_swap (by decide)
    · simp [hdisj]
  rw [hct, Multiset.coe_card, List.length_map]; rfl

/-- Non-vacuity witness: `validHatConfigs n` is nonempty for all `n` (via the `(1,1)`-diagonal
configuration). -/
theorem validHatConfigs_nonempty (n : ℕ) : (validHatConfigs n).Nonempty := by
  refine ⟨fun i j => if i = j then (1, 1) else (0, 0), mem_validHatConfigs.mpr ?_⟩
  have hrow : ∀ i : Fin n,
      hatLeftCheck (fun j => if i = j then ((1, 1) : Fin 2 × Fin 2) else (0, 0)) ≠ 0 := fun i => by
    rw [hatLeftCheck_ne_zero_iff, IsValidVertexProfile]; left
    refine ⟨?_, fun j => by split_ifs <;> simp⟩
    have hf : (Finset.univ.filter fun j : Fin n =>
        (if i = j then ((1, 1) : Fin 2 × Fin 2) else (0, 0)) = (1, 1)) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases h : i = j <;> simp [h, Ne.symm]
    rw [hf, Finset.card_singleton]
  refine ⟨hrow, fun j => ?_⟩
  rw [hatRightCheck_def]
  have heq : (fun i => if i = j then ((1, 1) : Fin 2 × Fin 2) else (0, 0)) =
      (fun i => if j = i then ((1, 1) : Fin 2 × Fin 2) else (0, 0)) :=
    funext fun i => by by_cases h : i = j <;> simp [h, Ne.symm]
  rw [heq]; exact hrow j

end

end Papers.arxiv_2601_18232

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.Embedding
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Occupation Sectors and Orthogonal Binomial Thinning (Section 4.2.2)

This module formalizes Lemma 4.3 (`lem:binomial-thinning`), copy-count monotonicity (`eq:k-less-m`),
the binomial Chernoff tail (`eq:bin-tail`), and the trace-distance transfer to `ω_{G,q}^{⊗n}`
(`eq:graph-trace-bound`) from Section 4.2 of *Fidelity Estimation to a Known Quantum State Is Nearly
Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo).

## Main definitions

* `sectorIsometry`, `symSectorIsometry`, `binomialProb`: occupation-sector isometries `J_S`,
  symmetric sector isometries `V_{n,k}` (`eq:Vnk-def`), and binomial weights `b_{n,q}(k)`.
* `avgEmbeddedPureState`, `avgEmbeddedMixedState`, `avgEmbeddedMixedStateFin`: `n`-copy
  prior-averaged embedded pure and mixed states `Φ̄_{μ,q}^{(n)}` and `Ω̄_{μ,q}^{(n)}`.

## Main results

* `orthogonal_binomial_thinning`, `traceDistance_binomial_thinning`: Lemma 4.3
  (`lem:binomial-thinning`, `eq:binomial-direct-sum`, `eq:binomial-trace-exact`).
* `traceDistance_avgPureState_le_of_le`, `binomial_upper_tail_bound`,
  `traceDistance_avgEmbeddedPureState_le`, `traceDistance_avgEmbeddedMixedState_le`,
  `traceDistance_avgEmbeddedMixedStateFin_le`: copy monotonicity (`eq:k-less-m`), binomial tail
  (`eq:bin-tail`), and trace-distance transfer (`eq:graph-trace-bound`).
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology

namespace Papers.arxiv_2608_01770

section BinomialThinning

/-- Occupation-sector isometry `J_S : (T ⊗ E)^{⊗k} → ((T ⊕ B) ⊗ E)^{⊗n}` for `S ⊆ Fin n` with
`|S| = k`, placing the `j`-th input tensor factor at `S.orderEmbOfFin hS j` and `|ϕ⟩_{BE}` outside
`S` (`main.tex:1252-1258`). -/
noncomputable def sectorIsometry (r n k : ℕ) (S : Finset (Fin n)) (hS : S.card = k) :
    Matrix (Fin n → (Fin r ⊕ Fin r) × Fin r) (Fin k → Fin r × Fin r) ℂ :=
  Matrix.of fun a b ↦
    if ∀ t : Fin n, (a t).1.isLeft ↔ t ∈ S then
      (∏ j : Fin k,
        match a (S.orderEmbOfFin hS j) with
        | (Sum.inl i, e) => if (i, e) = b j then (1 : ℂ) else 0
        | (Sum.inr _, _) => 0) *
      (∏ t ∈ Finset.univ \ S,
        match a t with
        | (Sum.inl _, _) => 0
        | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))
    else 0

/-- Symmetric occupation-sector isometry `V_{n,k} = C(n,k)^{-1/2} ∑_{|S|=k} J_S` (`eq:Vnk-def`). -/
noncomputable def symSectorIsometry (r n k : ℕ) :
    Matrix (Fin n → (Fin r ⊕ Fin r) × Fin r) (Fin k → Fin r × Fin r) ℂ :=
  ((Real.sqrt (n.choose k : ℝ) : ℂ)⁻¹) •
    ∑ S : {S : Finset (Fin n) // S.card = k}, sectorIsometry r n k S.1 S.2

/-- Binomial probability weight `b_{n,q}(k) = C(n, k) q^k (1 - q)^{n - k}`. -/
def binomialProb (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)

/-- `n`-copy prior-averaged embedded pure state `Φ̄_{μ,q}^{(n)} = 𝔼_{G ~ μ} |Φ_{G,q}⟩⟨Φ_{G,q}|^{⊗n}`
(`lem:binomial-thinning`). -/
noncomputable def avgEmbeddedPureState {r : ℕ} (μ : Measure (Matrix (Fin r) (Fin r) ℂ))
    (q : ℝ) (n : ℕ) :
    Matrix (Fin n → (Fin r ⊕ Fin r) × Fin r) (Fin n → (Fin r ⊕ Fin r) × Fin r) ℂ :=
  matrixIntegral (fun G ↦ tensorPowMatrix (pureState (embeddedPureVec G q)) n) μ

/-- `n`-copy prior-averaged embedded mixed state `Ω̄_{μ,q}^{(n)} = 𝔼_{G ~ μ} ω_{G,q}^{⊗n}`
(`main.tex:1371-1372`). -/
noncomputable def avgEmbeddedMixedState {r : ℕ} (μ : Measure (Matrix (Fin r) (Fin r) ℂ))
    (q : ℝ) (n : ℕ) :
    Matrix (Fin n → Fin r ⊕ Fin r) (Fin n → Fin r ⊕ Fin r) ℂ :=
  matrixIntegral (fun G ↦ tensorPowMatrix (embeddedState G q) n) μ

/-- `Fin (2 * r)`-indexed `n`-copy prior-averaged embedded mixed state. -/
noncomputable def avgEmbeddedMixedStateFin {r : ℕ} (μ : Measure (Matrix (Fin r) (Fin r) ℂ))
    (q : ℝ) (n : ℕ) :
    Matrix (Fin n → Fin (2 * r)) (Fin n → Fin (2 * r)) ℂ :=
  matrixIntegral (fun G ↦ tensorPowMatrix (embeddedStateFin G q) n) μ

/-- Definitional unfolding of `avgEmbeddedMixedStateFin`. -/
theorem avgEmbeddedMixedStateFin_eq {r : ℕ} (μ : Measure (Matrix (Fin r) (Fin r) ℂ))
    (q : ℝ) (n : ℕ) :
    avgEmbeddedMixedStateFin μ q n =
      matrixIntegral (fun G ↦ tensorPowMatrix (embeddedStateFin G q) n) μ := by
  unfold avgEmbeddedMixedStateFin; rfl

theorem sectorIsometry_conjTranspose_mul_eq_zero {r n k l : ℕ}
    {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = l) (hne : S ≠ T) :
    (sectorIsometry r n k S hS)ᴴ * sectorIsometry r n l T hT = 0 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIsometry, Matrix.of_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases haS : ∀ t : Fin n, (a t).1.isLeft ↔ t ∈ S
  · have haT : ¬ ∀ t : Fin n, (a t).1.isLeft ↔ t ∈ T := by
      intro hT'
      apply hne
      ext t
      exact (haS t).symm.trans (hT' t)
    simp [haT]
  · simp [haS]

theorem sectorIsometry_isometry {r n k : ℕ} (hr : 0 < r)
    (S : Finset (Fin n)) (hS : S.card = k) :
    (sectorIsometry r n k S hS)ᴴ * sectorIsometry r n k S hS = 1 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sectorIsometry, Matrix.of_apply,
    Matrix.one_apply]
  -- Parameterize multi-indices `a` with `{t | (a t).1.isLeft} = S` by `(u : Fin k → Fin r × Fin r)`
  -- and `(v : {t : Fin n // t ∉ S} → Fin r × Fin r)`.
  let emb : Fin k ↪o Fin n := S.orderEmbOfFin hS
  let eS : Fin k ≃ {t : Fin n // t ∈ S} := S.orderIsoOfFin hS |>.toEquiv
  let build : (Fin k → Fin r × Fin r) × ({t : Fin n // t ∉ S} → Fin r × Fin r) →
      (Fin n → (Fin r ⊕ Fin r) × Fin r) := fun p t ↦
    if ht : t ∈ S then
      let q := p.1 (eS.symm ⟨t, ht⟩)
      (Sum.inl q.1, q.2)
    else
      let q := p.2 ⟨t, ht⟩
      (Sum.inr q.1, q.2)
  have hbuild_left (p : (Fin k → Fin r × Fin r) × ({t : Fin n // t ∉ S} → Fin r × Fin r))
      (t : Fin n) : (build p t).1.isLeft ↔ t ∈ S := by
    dsimp [build]
    split_ifs with ht <;> simp [ht]
  have hbuild_emb (p : (Fin k → Fin r × Fin r) × ({t : Fin n // t ∉ S} → Fin r × Fin r))
      (j : Fin k) : build p (emb j) = (Sum.inl (p.1 j).1, (p.1 j).2) := by
    have hmem : emb j ∈ S := S.orderEmbOfFin_mem hS j
    have heq : eS.symm ⟨emb j, hmem⟩ = j := by
      apply eS.injective
      simp only [Equiv.apply_symm_apply]
      rfl
    simp [build, hmem, heq]
  have hbuild_notMem (p : (Fin k → Fin r × Fin r) × ({t : Fin n // t ∉ S} → Fin r × Fin r))
      (t : Fin n) (ht : t ∉ S) : build p t = (Sum.inr (p.2 ⟨t, ht⟩).1, (p.2 ⟨t, ht⟩).2) := by
    simp [build, ht]
  -- Rewrite sum over `a` as sum over `p = (u, v)` via bijection on the filter `hS`.
  have hsum_filter :
      (∑ a : Fin n → (Fin r ⊕ Fin r) × Fin r,
        star (if ∀ t, (a t).1.isLeft ↔ t ∈ S then
          (∏ j : Fin k, match a (emb j) with
            | (Sum.inl i, e) => if (i, e) = b₁ j then (1 : ℂ) else 0
            | (Sum.inr _, _) => 0) *
          (∏ t ∈ Finset.univ \ S, match a t with
            | (Sum.inl _, _) => 0
            | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))
        else 0) *
        (if ∀ t, (a t).1.isLeft ↔ t ∈ S then
          (∏ j : Fin k, match a (emb j) with
            | (Sum.inl i, e) => if (i, e) = b₂ j then (1 : ℂ) else 0
            | (Sum.inr _, _) => 0) *
          (∏ t ∈ Finset.univ \ S, match a t with
            | (Sum.inl _, _) => 0
            | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))
        else 0)) =
      ∑ p : (Fin k → Fin r × Fin r) × ({t : Fin n // t ∉ S} → Fin r × Fin r),
        (∏ j : Fin k, (if p.1 j = b₁ j then (1 : ℂ) else 0) *
            (if p.1 j = b₂ j then (1 : ℂ) else 0)) *
        (∏ t : {t : Fin n // t ∉ S},
            star ((maxEntangledB r).ofLp (p.2 t)) * (maxEntangledB r).ofLp (p.2 t)) := by
    have hpull (a : Fin n → (Fin r ⊕ Fin r) × Fin r) :
        star (if ∀ t, (a t).1.isLeft ↔ t ∈ S then
            (∏ j : Fin k, match a (emb j) with
              | (Sum.inl i, e) => if (i, e) = b₁ j then (1 : ℂ) else 0
              | (Sum.inr _, _) => 0) *
            (∏ t ∈ Finset.univ \ S, match a t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))
          else 0) *
          (if ∀ t, (a t).1.isLeft ↔ t ∈ S then
            (∏ j : Fin k, match a (emb j) with
              | (Sum.inl i, e) => if (i, e) = b₂ j then (1 : ℂ) else 0
              | (Sum.inr _, _) => 0) *
            (∏ t ∈ Finset.univ \ S, match a t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))
          else 0) =
        if ∀ t, (a t).1.isLeft ↔ t ∈ S then
          star ((∏ j : Fin k, match a (emb j) with
              | (Sum.inl i, e) => if (i, e) = b₁ j then (1 : ℂ) else 0
              | (Sum.inr _, _) => 0) *
            (∏ t ∈ Finset.univ \ S, match a t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))) *
          ((∏ j : Fin k, match a (emb j) with
              | (Sum.inl i, e) => if (i, e) = b₂ j then (1 : ℂ) else 0
              | (Sum.inr _, _) => 0) *
            (∏ t ∈ Finset.univ \ S, match a t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e)))
        else 0 := by split_ifs <;> simp
    simp_rw [hpull]
    rw [← Finset.sum_filter (p := fun a : Fin n → (Fin r ⊕ Fin r) × Fin r ↦
      ∀ t, (a t).1.isLeft ↔ t ∈ S)]
    refine (Finset.sum_bij (fun p _ ↦ build p) ?_ ?_ ?_ ?_).symm
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbuild_left p⟩
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (funext fun j ↦ Prod.ext ?_ ?_) (funext fun j ↦ Prod.ext ?_ ?_)
      · have hj := congrFun heq (emb j)
        rw [hbuild_emb, hbuild_emb] at hj
        exact congrArg (fun x : (Fin r ⊕ Fin r) × Fin r ↦ match x.1 with
          | Sum.inl i => i | Sum.inr i => i) hj
      · have hj := congrFun heq (emb j)
        rw [hbuild_emb, hbuild_emb] at hj
        exact congrArg (fun x : (Fin r ⊕ Fin r) × Fin r ↦ x.2) hj
      · have ht := congrFun heq j.1
        rw [hbuild_notMem p₁ j.1 j.2, hbuild_notMem p₂ j.1 j.2] at ht
        exact congrArg (fun x : (Fin r ⊕ Fin r) × Fin r ↦ match x.1 with
          | Sum.inl i => i | Sum.inr i => i) ht
      · have ht := congrFun heq j.1
        rw [hbuild_notMem p₁ j.1 j.2, hbuild_notMem p₂ j.1 j.2] at ht
        exact congrArg (fun x : (Fin r ⊕ Fin r) × Fin r ↦ x.2) ht
    · intro a ha
      have haS : ∀ t, (a t).1.isLeft ↔ t ∈ S := (Finset.mem_filter.mp ha).2
      let u : Fin k → Fin r × Fin r := fun j ↦ match a (emb j) with
        | (Sum.inl i, e) => (i, e)
        | (Sum.inr i, e) => (i, e)
      let v : {t : Fin n // t ∉ S} → Fin r × Fin r := fun t ↦ match a t.1 with
        | (Sum.inl i, e) => (i, e)
        | (Sum.inr i, e) => (i, e)
      refine ⟨(u, v), Finset.mem_univ _, ?_⟩
      ext t
      · by_cases ht : t ∈ S
        · have hl : (a t).1.isLeft := (haS t).mpr ht
          cases hat : a t with
          | mk x e =>
            cases x with
            | inl i =>
              have heq : emb (eS.symm ⟨t, ht⟩) = t := by
                have := eS.apply_symm_apply ⟨t, ht⟩
                exact congrArg Subtype.val this
              simp [build, ht, u, heq, hat]
            | inr i => simp [hat] at hl
        · have hl : ¬ (a t).1.isLeft := by rw [haS]; exact ht
          cases hat : a t with
          | mk x e =>
            cases x with
            | inl i => simp [hat] at hl
            | inr i => simp [build, ht, v, hat]
      · by_cases ht : t ∈ S
        · have heq : emb (eS.symm ⟨t, ht⟩) = t := by
            have := eS.apply_symm_apply ⟨t, ht⟩
            exact congrArg Subtype.val this
          cases hat : a t with
          | mk x e =>
            cases x <;> simp [build, ht, u, heq, hat]
        · cases hat : a t with
          | mk x e =>
            cases x <;> simp [build, ht, v, hat]
    · intro p _
      simp only [hbuild_emb, star_mul', star_prod]
      have hprod1 :
          (∏ j : Fin k, star (if p.1 j = b₁ j then (1 : ℂ) else 0)) *
            (∏ j : Fin k, if p.1 j = b₂ j then (1 : ℂ) else 0) =
          ∏ j : Fin k, (if p.1 j = b₁ j then (1 : ℂ) else 0) *
            (if p.1 j = b₂ j then (1 : ℂ) else 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      have hprod2 :
          (∏ t ∈ Finset.univ \ S,
            star (match build p t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))) *
          (∏ t ∈ Finset.univ \ S,
            match build p t with
            | (Sum.inl _, _) => 0
            | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e)) =
          ∏ t : {t : Fin n // t ∉ S},
            star ((maxEntangledB r).ofLp (p.2 t)) * (maxEntangledB r).ofLp (p.2 t) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun t ht ↦ ⟨t, (Finset.mem_sdiff.mp ht).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro t _; exact ⟨t.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
        · intro t ht
          have hnt : t ∉ S := (Finset.mem_sdiff.mp ht).2
          simp [hbuild_notMem p t hnt]
      calc
        (∏ j, (if p.1 j = b₁ j then (1 : ℂ) else 0) * (if p.1 j = b₂ j then (1 : ℂ) else 0)) *
            ∏ t : {t : Fin n // t ∉ S},
              star ((maxEntangledB r).ofLp (p.2 t)) * (maxEntangledB r).ofLp (p.2 t)
          = ((∏ j, star (if p.1 j = b₁ j then (1 : ℂ) else 0)) *
              (∏ j, if p.1 j = b₂ j then (1 : ℂ) else 0)) *
            ((∏ t ∈ Finset.univ \ S,
              star (match build p t with
                | (Sum.inl _, _) => 0
                | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))) *
            (∏ t ∈ Finset.univ \ S,
              match build p t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))) := by rw [hprod1, hprod2]
        _ = _ := by ring
  trans ∑ u : Fin k → Fin r × Fin r,
      (∏ j : Fin k, (if u j = b₁ j then (1 : ℂ) else 0) *
        (if u j = b₂ j then (1 : ℂ) else 0)) *
      ∑ v : {t : Fin n // t ∉ S} → Fin r × Fin r,
        ∏ t : {t : Fin n // t ∉ S},
          star ((maxEntangledB r).ofLp (v t)) * (maxEntangledB r).ofLp (v t)
  · rw [hsum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only
    rw [Finset.mul_sum]
  have hsum_v :
      (∑ v : {t : Fin n // t ∉ S} → Fin r × Fin r,
        ∏ t : {t : Fin n // t ∉ S},
          star ((maxEntangledB r).ofLp (v t)) * (maxEntangledB r).ofLp (v t)) = 1 := by
    rw [← Fintype.prod_sum (fun _ q ↦ star ((maxEntangledB r).ofLp q) * (maxEntangledB r).ofLp q)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    have hnorm := norm_maxEntangledB hr
    have hsq : ∑ q : Fin r × Fin r, ‖(maxEntangledB r).ofLp q‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm, one_pow]
    have hcast :
        ∑ q : Fin r × Fin r,
          star ((maxEntangledB r).ofLp q) * (maxEntangledB r).ofLp q =
        ((∑ q : Fin r × Fin r, ‖(maxEntangledB r).ofLp q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hcast, hsq, Complex.ofReal_one]
  simp_rw [hsum_v, mul_one]
  rw [Finset.sum_eq_single b₁]
  · by_cases h12 : b₁ = b₂
    · subst h12; simp
    · simp only [h12, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, b₁ j ≠ b₂ j := Function.ne_iff.mp h12
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · intro u _ hu
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ b₁ j := Function.ne_iff.mp hu
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  · intro h; exact absurd (Finset.mem_univ _) h

theorem symSectorIsometry_isometry {r n k : ℕ} (hr : 0 < r) (hk : k ≤ n) :
    (symSectorIsometry r n k)ᴴ * symSectorIsometry r n k = 1 := by
  unfold symSectorIsometry
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  have hinner (S : {S : Finset (Fin n) // S.card = k}) :
      ∑ T : {S : Finset (Fin n) // S.card = k},
        (sectorIsometry r n k S.1 S.2)ᴴ * sectorIsometry r n k T.1 T.2 = 1 := by
    rw [Finset.sum_eq_single S]
    · exact sectorIsometry_isometry hr S.1 S.2
    · intro T _ hTS
      exact sectorIsometry_conjTranspose_mul_eq_zero S.2 T.2
        (fun h ↦ hTS (Subtype.ext h.symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
    rw [Fintype.card_subtype]
    have hpow : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hch_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hcoeff :
      star ((Real.sqrt (n.choose k : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n.choose k : ℝ) : ℂ)⁻¹) *
        (n.choose k : ℂ) = 1 := by
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hk)))
  rw [hcoeff, one_smul]

theorem symSectorIsometry_orthogonal {r n k l : ℕ} (hkl : k ≠ l) :
    (symSectorIsometry r n k)ᴴ * symSectorIsometry r n l = 0 := by
  unfold symSectorIsometry
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_sum,
    Matrix.sum_mul]
  have hzero :
      ∑ S : {S : Finset (Fin n) // S.card = k},
        (sectorIsometry r n k S.1 S.2)ᴴ *
          ∑ T : {S : Finset (Fin n) // S.card = l}, sectorIsometry r n l T.1 T.2 = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    exact sectorIsometry_conjTranspose_mul_eq_zero S.2 T.2 (fun h ↦ hkl (by rw [← S.2, h, T.2]))
  rw [hzero, smul_zero, smul_zero]

/-- Expansion of `|Φ_{G,q}⟩^{⊗n}` across occupation sectors `k = 0, …, n` (`main.tex:1304-1310`). -/
theorem tensorPowVec_embeddedPureVec_eq_sum {r n : ℕ}
    (G : Matrix (Fin r) (Fin r) ℂ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (tensorPowVec (embeddedPureVec G q) n).ofLp =
      ∑ k : Fin (n + 1),
        (((Real.sqrt (binomialProb n q k.1) : ℝ) : ℂ) •
          (symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp)) := by
  -- Expand directly at each multi-index `a : Fin n → (Fin r ⊕ Fin r) × Fin r`, whose left-support
  -- `S_a = {t | (a t).1.isLeft}` has unique cardinality `k_a = S_a.card ≤ n`.
  ext a
  let Sa : Finset (Fin n) := Finset.univ.filter fun t ↦ (a t).1.isLeft
  have hSa_le : Sa.card ≤ n := by
    calc
      Sa.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  let ka : Fin (n + 1) := ⟨Sa.card, Nat.lt_succ_of_le hSa_le⟩
  have hJ_mulVec (k : ℕ) (S : Finset (Fin n)) (hS : S.card = k) :
      (sectorIsometry r n k S hS *ᵥ (tensorPowVec (normalizedVec G) k).ofLp) a =
        if S = Sa then
          (∏ t ∈ Sa, match a t with
            | (Sum.inl i, e) => (normalizedVec G).ofLp (i, e)
            | (Sum.inr _, _) => 0) *
          (∏ t ∈ Finset.univ \ Sa, match a t with
            | (Sum.inl _, _) => 0
            | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e))
        else 0 := by
    have hcond : (∀ t, (a t).1.isLeft ↔ t ∈ S) ↔ S = Sa := by
      constructor
      · intro h; ext t; simp [Sa, h t]
      · rintro rfl t; simp [Sa]
    simp only [Matrix.mulVec, dotProduct, sectorIsometry, Matrix.of_apply, tensorPowVec_apply]
    by_cases hSSa : S = Sa
    · have hAll : ∀ t, (a t).1.isLeft ↔ t ∈ S := hcond.mpr hSSa
      rw [ite_eq_left hSSa, ← hSSa]
      simp only [ite_eq_left hAll]
      let b0 : Fin k → Fin r × Fin r := fun j ↦ match a (S.orderEmbOfFin hS j) with
        | (Sum.inl i, e) => (i, e)
        | (Sum.inr i, e) => (i, e)
      rw [Finset.sum_eq_single b0]
      · have hprod1 :
            (∏ j : Fin k, match a (S.orderEmbOfFin hS j) with
              | (Sum.inl i, e) => if (i, e) = b0 j then (1 : ℂ) else 0
              | (Sum.inr _, _) => 0) = 1 := by
          refine Finset.prod_eq_one fun j _ ↦ ?_
          have hmem : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
          have hl : (a (S.orderEmbOfFin hS j)).1.isLeft := (hAll _).mpr hmem
          cases hat : a (S.orderEmbOfFin hS j) with
          | mk x e =>
            cases x with
            | inl i => simp [b0, hat]
            | inr i => simp [hat] at hl
        have hprod2 :
            ∏ j : Fin k, (normalizedVec G).ofLp (b0 j) =
              ∏ t ∈ S, match a t with
                | (Sum.inl i, e) => (normalizedVec G).ofLp (i, e)
                | (Sum.inr _, _) => 0 := by
          refine Finset.prod_bij (fun j _ ↦ S.orderEmbOfFin hS j) ?_ ?_ ?_ ?_
          · intro j _; exact S.orderEmbOfFin_mem hS j
          · intro j₁ _ j₂ _ h; exact (S.orderEmbOfFin hS).injective h
          · intro t ht
            let eS : Fin k ≃o S := S.orderIsoOfFin hS
            refine ⟨eS.symm ⟨t, ht⟩, Finset.mem_univ _, ?_⟩
            have := eS.apply_symm_apply ⟨t, ht⟩
            exact congrArg Subtype.val this
          · intro j _
            have hmem : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
            have hl : (a (S.orderEmbOfFin hS j)).1.isLeft := (hAll _).mpr hmem
            cases hat : a (S.orderEmbOfFin hS j) with
            | mk x e =>
              cases x with
              | inl i => simp [b0, hat]
              | inr i => simp [hat] at hl
        rw [hprod1, one_mul, mul_comm, hprod2]
      · intro b _ hb
        obtain ⟨j, hj⟩ : ∃ j, b j ≠ b0 j := Function.ne_iff.mp hb
        have hzero :
            (∏ l : Fin k, match a (S.orderEmbOfFin hS l) with
              | (Sum.inl i, e) => if (i, e) = b l then (1 : ℂ) else 0
              | (Sum.inr _, _) => 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          have hmem : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
          have hl : (a (S.orderEmbOfFin hS j)).1.isLeft := (hAll _).mpr hmem
          cases hat : a (S.orderEmbOfFin hS j) with
          | mk x e =>
            cases x with
            | inl i =>
              have hne : (i, e) ≠ b j := by
                have hb0 : b0 j = (i, e) := by simp [b0, hat]
                rw [← hb0]; exact hj.symm
              simp [hne]
            | inr i => simp [hat] at hl
        rw [hzero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬ ∀ t, (a t).1.isLeft ↔ t ∈ S := mt hcond.mp hSSa
      simp [hnot, hSSa]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ka]
  · -- Evaluate the unique nonzero sector `ka = Sa.card`.
    unfold symSectorIsometry
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨Sa, rfl⟩]
    · rw [hJ_mulVec ka.1 Sa rfl]
      simp only [↓reduceIte, ka]
      -- Simplify the scalar factor `√(b_{n,q}(k)) * (√C(n,k))⁻¹ = (√q)^k * (√(1-q))^{n-k}`.
      have hscalar :
          ((Real.sqrt (binomialProb n q Sa.card) : ℝ) : ℂ) *
            ((Real.sqrt (n.choose Sa.card : ℝ) : ℂ)⁻¹) =
          (Real.sqrt q : ℂ) ^ Sa.card * (Real.sqrt (1 - q) : ℂ) ^ (n - Sa.card) := by
        have hch_pos : 0 < (n.choose Sa.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hSa_le)
        have h1q : 0 ≤ 1 - q := by linarith
        have hreal :
            Real.sqrt (binomialProb n q Sa.card) * (Real.sqrt (n.choose Sa.card : ℝ))⁻¹ =
              Real.sqrt q ^ Sa.card * Real.sqrt (1 - q) ^ (n - Sa.card) := by
          have hsqrt_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : Real.sqrt (x ^ m) = Real.sqrt x ^ m := by
            rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hx m) (pow_nonneg (Real.sqrt_nonneg x) m),
              sq, ← mul_pow, Real.mul_self_sqrt hx]
          unfold binomialProb
          rw [Real.sqrt_mul (mul_nonneg hch_pos.le (pow_nonneg hq0 _)),
            Real.sqrt_mul hch_pos.le, hsqrt_pow q hq0, hsqrt_pow (1 - q) h1q]
          have hsr_ne : Real.sqrt (n.choose Sa.card : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr hch_pos)
          field_simp [hsr_ne]
        have hcast := congrArg (Complex.ofReal) hreal
        simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] using hcast
      rw [← mul_assoc, hscalar, tensorPowVec_apply]
      -- Split `∏ t : Fin n, (embeddedPureVec G q).ofLp (a t)` into `Sa` and `Finset.univ \ Sa`.
      have hsplit :
          ∏ t : Fin n, (embeddedPureVec G q).ofLp (a t) =
          (∏ t ∈ Sa, (embeddedPureVec G q).ofLp (a t)) *
          (∏ t ∈ Finset.univ \ Sa, (embeddedPureVec G q).ofLp (a t)) := by
        exact (Finset.prod_mul_prod_compl Sa _).symm
      rw [hsplit]
      have hL :
          ∏ t ∈ Sa, (embeddedPureVec G q).ofLp (a t) =
          (Real.sqrt q : ℂ) ^ Sa.card *
            ∏ t ∈ Sa, match a t with
              | (Sum.inl i, e) => (normalizedVec G).ofLp (i, e)
              | (Sum.inr _, _) => 0 := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hl : (a t).1.isLeft := (Finset.mem_filter.mp ht).2
        cases hat : a t with
        | mk x e =>
          cases x with
          | inl i => exact embeddedPureVec_inl G q i e
          | inr i => simp [hat] at hl
      have hR :
          ∏ t ∈ Finset.univ \ Sa, (embeddedPureVec G q).ofLp (a t) =
          (Real.sqrt (1 - q) : ℂ) ^ (n - Sa.card) *
            ∏ t ∈ Finset.univ \ Sa, match a t with
              | (Sum.inl _, _) => 0
              | (Sum.inr i, e) => (maxEntangledB r).ofLp (i, e) := by
        have hcard_sdiff : (Finset.univ \ Sa).card = n - Sa.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [← hcard_sdiff, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        have hl : ¬ (a t).1.isLeft := by
          have := (Finset.mem_sdiff.mp ht).2
          simpa [Sa] using this
        cases hat : a t with
        | mk x e =>
          cases x with
          | inl i => simp [hat] at hl
          | inr i => exact embeddedPureVec_inr G q i e
      rw [hL, hR]
      ring
    · intro S _ hS
      rw [hJ_mulVec ka.1 S.1 S.2]
      have hne : S.1 ≠ Sa := fun h ↦ hS (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    unfold symSectorIsometry
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hzero :
        ∑ S : {S : Finset (Fin n) // S.card = k.1},
          (sectorIsometry r n k.1 S.1 S.2 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp) a = 0 := by
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [hJ_mulVec k.1 S.1 S.2]
      have hne : S.1 ≠ Sa := fun h ↦ hk (Fin.ext (by rw [← S.2, h]))
      simp [hne]
    rw [hzero, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite root-of-unity orthogonality: for `ζ = exp(2π i / (n + 1))` and `k, l : Fin (n + 1)`,
`(n + 1)⁻¹ ∑_{t=0}^n (ζ^t)^k * star ((ζ^t)^l) = if k = l then 1 else 0`. -/
private lemma avg_root_of_unity_phase {n : ℕ} (k l : Fin (n + 1)) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
    (((n + 1 : ℕ) : ℂ)⁻¹) *
        ∑ t : Fin (n + 1), (ζ ^ (t : ℕ)) ^ (k : ℕ) * star ((ζ ^ (t : ℕ)) ^ (l : ℕ)) =
      if k = l then 1 else 0 := by
  intro ζ
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have hnorm_ζ : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show 2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ) =
        ((2 * Real.pi / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hstar_ζ : star ζ = ζ⁻¹ := by
    have hmul : starRingEnd ℂ ζ * ζ = 1 := by
      rw [Complex.conj_mul', hnorm_ζ, Complex.ofReal_one, one_pow]
    exact eq_inv_of_mul_eq_one_left hmul
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hterm (t : Fin (n + 1)) :
        (ζ ^ (t : ℕ)) ^ (k : ℕ) * star ((ζ ^ (t : ℕ)) ^ (k : ℕ)) = 1 := by
      rw [star_pow, star_pow, hstar_ζ, ← mul_pow, ← mul_pow,
        mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow, one_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn1_ne
  · simp only [hkl, ↓reduceIte]
    -- Write `w = ζ^((k : ℤ) - (l : ℤ))`, note `w ≠ 1` and `w^(n + 1) = 1`, so `∑_{t=0}^n w^t = 0`.
    let d : ℤ := (k : ℤ) - (l : ℤ)
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / ((n + 1 : ℕ) : ℂ))
    have hterm (t : Fin (n + 1)) :
        (ζ ^ (t : ℕ)) ^ (k : ℕ) * star ((ζ ^ (t : ℕ)) ^ (l : ℕ)) = w ^ (t : ℕ) := by
      rw [star_pow, star_pow, hstar_ζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      dsimp [w, d]
      push_cast
      ring
    simp_rw [hterm]
    have hw_pow : w ^ (n + 1) = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have harg :
          ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / ((n + 1 : ℕ) : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hn1_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨m, hm⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have heqC : (d : ℂ) / ((n + 1 : ℕ) : ℂ) = (m : ℂ) := by
        have h1 : (d : ℂ) / ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          have : 2 * Real.pi * Complex.I * (d : ℂ) / ((n + 1 : ℕ) : ℂ) =
              (d : ℂ) / ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by ring
          rw [← this, hm]
        exact mul_right_cancel₀ hpi h1
      have hmulC : (d : ℂ) = (m : ℂ) * ((n + 1 : ℕ) : ℂ) := (div_eq_iff hn1_ne).mp heqC
      have hmulZ : d = m * ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hmulC
      have hd_ne : d ≠ 0 := by
        dsimp [d]; intro h0; exact hkl (Fin.ext (by omega))
      have hd_abs : |d| < ((n + 1 : ℕ) : ℤ) := by
        dsimp [d]; rw [abs_lt]; constructor <;> omega
      have hm_ne : m ≠ 0 := by
        intro hm0; rw [hm0, zero_mul] at hmulZ; exact hd_ne hmulZ
      have hm_ge1 : 1 ≤ |m| := Int.one_le_abs hm_ne
      have hge : ((n + 1 : ℕ) : ℤ) ≤ |d| := by
        rw [hmulZ, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (n + 1 : ℕ))]
        nlinarith
      omega
    have hsum0 : ∑ t : Fin (n + 1), w ^ (t : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ w ^ t) (n + 1), geom_sum_eq hw_ne1, hw_pow, sub_self,
        zero_div]
    rw [hsum0, mul_zero]

/-- Entrywise boundedness and integrability of `tensorPowMatrix (pureState (embeddedPureVec G q)) n`
under any probability measure on nonzero matrices. -/
private lemma integrable_embeddedPureState_entry {r n : ℕ}
    {μ : Measure (Matrix (Fin r) (Fin r) ℂ)} [IsProbabilityMeasure μ]
    (hr : 0 < r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hnonzero : ∀ᵐ G ∂μ, G ≠ 0)
    (a b : Fin n → (Fin r ⊕ Fin r) × Fin r) :
    Integrable (fun G ↦ tensorPowMatrix (pureState (embeddedPureVec G q)) n a b) μ := by
  have hcoord (p : (Fin r ⊕ Fin r) × Fin r) :
      Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (embeddedPureVec G q).ofLp p) := by
    cases h : p.1 with
    | inl i =>
      have heq : (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (embeddedPureVec G q).ofLp p) =
          (fun G ↦ (Real.sqrt q : ℂ) * (normalizedVec G).ofLp (i, p.2)) := by
        funext G
        cases p with | mk x e => cases h; exact embeddedPureVec_inl G q i e
      rw [heq]
      exact measurable_const.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) (i, p.2)).measurable.comp measurable_normalizedVec)
    | inr i =>
      have heq : (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (embeddedPureVec G q).ofLp p) =
          (fun _ ↦ (Real.sqrt (1 - q) : ℂ) * (maxEntangledB r).ofLp (i, p.2)) := by
        funext G
        cases p with | mk x e => cases h; exact embeddedPureVec_inr G q i e
      rw [heq]
      exact measurable_const
  have hmeas : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦
      tensorPowMatrix (pureState (embeddedPureVec G q)) n a b) := by
    simp only [tensorPowMatrix_apply, pureState_apply]
    refine Finset.measurable_prod _ fun t _ ↦
      (hcoord (a t)).mul (Complex.continuous_conj.measurable.comp (hcoord (b t)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [hnonzero] with G hG
  rw [tensorPowMatrix_apply, norm_prod]
  calc
    ∏ t : Fin n, ‖pureState (embeddedPureVec G q) (a t) (b t)‖
      ≤ ∏ _t : Fin n, (1 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_
        rw [pureState_apply, norm_mul, norm_star]
        have h1 : ‖(embeddedPureVec G q).ofLp (a t)‖ ≤ 1 :=
          (PiLp.norm_apply_le _ (a t)).trans (norm_embeddedPureVec hr hq0 hq1 hG).le
        have h2 : ‖(embeddedPureVec G q).ofLp (b t)‖ ≤ 1 :=
          (PiLp.norm_apply_le _ (b t)).trans (norm_embeddedPureVec hr hq0 hq1 hG).le
        nlinarith [norm_nonneg ((embeddedPureVec G q).ofLp (a t)),
          norm_nonneg ((embeddedPureVec G q).ofLp (b t))]
    _ = 1 := by simp

private lemma norm_tensorPowMatrix_pureState_le_one {α : Type*} [Fintype α]
    {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) (k : ℕ) (a b : Fin k → α) :
    ‖tensorPowMatrix (pureState v) k a b‖ ≤ 1 := by
  rw [tensorPowMatrix_apply, norm_prod]
  calc
    ∏ t : Fin k, ‖pureState v (a t) (b t)‖
      ≤ ∏ _t : Fin k, (1 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_
        rw [pureState_apply, norm_mul, norm_star]
        have h1 : ‖v.ofLp (a t)‖ ≤ 1 := (PiLp.norm_apply_le v (a t)).trans hv.le
        have h2 : ‖v.ofLp (b t)‖ ≤ 1 := (PiLp.norm_apply_le v (b t)).trans hv.le
        nlinarith [norm_nonneg (v.ofLp (a t)), norm_nonneg (v.ofLp (b t))]
    _ = 1 := by simp

private lemma integrable_tensorPowMatrix_pureState_normalizedVec {r k : ℕ}
    {μ : Measure (Matrix (Fin r) (Fin r) ℂ)} [IsProbabilityMeasure μ]
    (hnonzero : ∀ᵐ G ∂μ, G ≠ 0) (x y : Fin k → Fin r × Fin r) :
    Integrable (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) k x y) μ := by
  have hmeas_normVec : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ normalizedVec G) :=
    measurable_normalizedVec
  have hmeas : Measurable (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) k x y) := by
    simp only [tensorPowMatrix_apply, pureState_apply]
    refine Finset.measurable_prod _ fun t _ ↦ Measurable.mul ?_ ?_
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℂ) (x t)).measurable.comp hmeas_normVec
    · exact Complex.continuous_conj.measurable.comp
        ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) (y t)).measurable.comp hmeas_normVec)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [hnonzero] with G hG
  exact norm_tensorPowMatrix_pureState_le_one (norm_normalizedVec hG) k x y

/-- **Lemma 4.3 (Orthogonal binomial thinning, `lem:binomial-thinning`, `eq:binomial-direct-sum`)**:
for any phase-invariant probability prior `μ` on nonzero `r × r` matrices,
`Φ̄_{μ,q}^{(n)} = ∑_{k=0}^n b_{n,q}(k) V_{n,k} Ψ̄_μ^{(k)} V_{n,k}^*`. -/
theorem orthogonal_binomial_thinning {r n : ℕ} (hr : 0 < r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {μ : Measure (Matrix (Fin r) (Fin r) ℂ)} [IsProbabilityMeasure μ]
    (hnonzero : ∀ᵐ G ∂μ, G ≠ 0)
    (hphase : ∀ c : ℂ, ‖c‖ = 1 → μ.map (fun G ↦ c • G) = μ) :
    avgEmbeddedPureState μ q n =
      ∑ k : Fin (n + 1),
        (binomialProb n q k.1 : ℂ) •
          (symSectorIsometry r n k.1 * avgPureState μ k.1 * (symSectorIsometry r n k.1)ᴴ) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
  have hnorm_ζ : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show 2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ) =
        ((2 * Real.pi / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_ζ_pow (t : Fin (n + 1)) : ‖ζ ^ (t : ℕ)‖ = 1 := by
    rw [norm_pow, hnorm_ζ, one_pow]
  -- For any `G ≠ 0`, averaging `|Φ_{ζ^t G, q}⟩⟨Φ_{ζ^t G, q}|^{⊗n}` over `t : Fin (n + 1)` cancels
  -- all cross-sector terms `k ≠ l`.
  have hpointwise (G : Matrix (Fin r) (Fin r) ℂ) (hG : G ≠ 0) :
      (((n + 1 : ℕ) : ℂ)⁻¹) •
        ∑ t : Fin (n + 1), tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n =
      ∑ k : Fin (n + 1),
        (binomialProb n q k.1 : ℂ) •
          (symSectorIsometry r n k.1 * tensorPowMatrix (pureState (normalizedVec G)) k.1 *
            (symSectorIsometry r n k.1)ᴴ) := by
    -- Express each `t`-term entrywise as a double sum over `k, l : Fin (n + 1)`.
    let u : ∀ k : Fin (n + 1), (Fin n → (Fin r ⊕ Fin r) × Fin r) → ℂ := fun k ↦
      ((Real.sqrt (binomialProb n q k.1) : ℝ) : ℂ) •
        (symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp)
    have hvec_t (t : Fin (n + 1)) :
        (tensorPowVec (embeddedPureVec (ζ ^ (t : ℕ) • G) q) n).ofLp =
        ∑ k : Fin (n + 1), ((ζ ^ (t : ℕ)) ^ k.1) • u k := by
      rw [tensorPowVec_embeddedPureVec_eq_sum (ζ ^ (t : ℕ) • G) hq0 hq1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [normalizedVec_phase_smul (hnorm_ζ_pow t) G, tensorPowVec_smul]
      change ((Real.sqrt (binomialProb n q k.1) : ℝ) : ℂ) •
          (symSectorIsometry r n k.1 *ᵥ
            (((ζ ^ (t : ℕ)) ^ k.1) • (tensorPowVec (normalizedVec G) k.1).ofLp)) = _
      rw [Matrix.mulVec_smul, smul_comm]
    have hmat_t (t : Fin (n + 1)) (a b : Fin n → (Fin r ⊕ Fin r) × Fin r) :
        tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n a b =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          ((ζ ^ (t : ℕ)) ^ k.1 * star ((ζ ^ (t : ℕ)) ^ l.1)) * (u k a * star (u l b)) := by
      rw [← pureState_tensorPowVec, pureState_apply, hvec_t t]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    ext a b
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hmat_t]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (t : Fin (n + 1)) (l : Fin (n + 1)) ↦
        ((ζ ^ (t : ℕ)) ^ _ * star ((ζ ^ (t : ℕ)) ^ l.1)) * (u _ a * star (u l b)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner (l : Fin (n + 1)) :
        (((n + 1 : ℕ) : ℂ)⁻¹) *
          ∑ t : Fin (n + 1),
            ((ζ ^ (t : ℕ)) ^ k.1 * star ((ζ ^ (t : ℕ)) ^ l.1)) * (u k a * star (u l b)) =
        (if k = l then (1 : ℂ) else 0) * (u k a * star (u l b)) := by
      rw [← Finset.sum_mul, ← mul_assoc, avg_root_of_unity_phase k l]
    simp_rw [hinner]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_mul]
      have hsq :
          (Real.sqrt (binomialProb n q k.1) : ℂ) * (Real.sqrt (binomialProb n q k.1) : ℂ) =
          (binomialProb n q k.1 : ℂ) := by
        have hnn : 0 ≤ binomialProb n q k.1 := by
          unfold binomialProb
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
            (pow_nonneg (by linarith) _)
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      have hmat :
          (symSectorIsometry r n k.1 * tensorPowMatrix (pureState (normalizedVec G)) k.1 *
            (symSectorIsometry r n k.1)ᴴ) a b =
          (symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp) a *
            star ((symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp) b) := by
        rw [← pureState_tensorPowVec]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply,
          Matrix.mulVec, dotProduct, star_sum, star_mul']
        rw [Finset.sum_mul]
        trans ∑ x, ∑ y,
            symSectorIsometry r n k.1 a x *
              ((tensorPowVec (normalizedVec G) k.1).ofLp x *
                star ((tensorPowVec (normalizedVec G) k.1).ofLp y)) *
              star (symSectorIsometry r n k.1 b y)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      have hu_eq :
          u k a * star (u k b) =
            (binomialProb n q k.1 : ℂ) *
              ((symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp) a *
                star ((symSectorIsometry r n k.1 *ᵥ
                  (tensorPowVec (normalizedVec G) k.1).ofLp) b)) := by
        dsimp [u]
        rw [map_mul, Complex.conj_ofReal]
        calc
          (Real.sqrt (binomialProb n q k.1) : ℂ) *
              (symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp) a *
            ((Real.sqrt (binomialProb n q k.1) : ℂ) *
              starRingEnd ℂ ((symSectorIsometry r n k.1 *ᵥ
                (tensorPowVec (normalizedVec G) k.1).ofLp) b))
            = ((Real.sqrt (binomialProb n q k.1) : ℂ) * (Real.sqrt (binomialProb n q k.1) : ℂ)) *
                ((symSectorIsometry r n k.1 *ᵥ (tensorPowVec (normalizedVec G) k.1).ofLp) a *
                  starRingEnd ℂ ((symSectorIsometry r n k.1 *ᵥ
                    (tensorPowVec (normalizedVec G) k.1).ofLp) b)) := by ring
          _ = _ := by rw [hsq]
      rw [hmat]
      exact hu_eq
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Integrate `hpointwise` over `G ~ μ`, using phase invariance for each `t : Fin (n + 1)`.
  ext a b
  have hphase_eq (t : Fin (n + 1)) :
      avgEmbeddedPureState μ q n a b =
      ∫ G, tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n a b ∂μ := by
    rw [avgEmbeddedPureState, matrixIntegral_apply]
    conv_lhs => rw [← hphase (ζ ^ (t : ℕ)) (hnorm_ζ_pow t)]
    have hsmul_meas : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ ζ ^ (t : ℕ) • G) :=
      (continuous_const_smul (ζ ^ (t : ℕ))).measurable
    have hae_meas : AEStronglyMeasurable
        (fun G : Matrix (Fin r) (Fin r) ℂ ↦ tensorPowMatrix (pureState (embeddedPureVec G q)) n a b)
        (μ.map (fun G ↦ ζ ^ (t : ℕ) • G)) := by
      rw [hphase (ζ ^ (t : ℕ)) (hnorm_ζ_pow t)]
      exact (integrable_embeddedPureState_entry hr hq0 hq1 hnonzero a b).aestronglyMeasurable
    exact integral_map hsmul_meas.aemeasurable hae_meas
  have havg_lhs :
      avgEmbeddedPureState μ q n a b =
      ∫ G, ((((n + 1 : ℕ) : ℂ)⁻¹) •
        ∑ t : Fin (n + 1), tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n) a b
        ∂μ := by
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by positivity
    have hsum_eq :
        avgEmbeddedPureState μ q n a b =
        (((n + 1 : ℕ) : ℂ)⁻¹) * ∑ t : Fin (n + 1),
          ∫ G, tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n a b ∂μ := by
      simp_rw [← hphase_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]
    rw [hsum_eq]
    have hint_t (t : Fin (n + 1)) :
        Integrable (fun G ↦
          tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n a b) μ := by
      have h1 := integrable_embeddedPureState_entry (μ := μ) hr hq0 hq1 hnonzero a b
      rw [← hphase (ζ ^ (t : ℕ)) (hnorm_ζ_pow t)] at h1
      have hsmul_meas : Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ ζ ^ (t : ℕ) • G) :=
        (continuous_const_smul (ζ ^ (t : ℕ))).measurable
      exact (integrable_map_measure h1.aestronglyMeasurable hsmul_meas.aemeasurable).mp h1
    rw [← integral_finsetSum _ (fun t _ ↦ hint_t t), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun G ↦ ?_)
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [havg_lhs]
  have hcongr :
      (fun G ↦ ((((n + 1 : ℕ) : ℂ)⁻¹) •
        ∑ t : Fin (n + 1),
          tensorPowMatrix (pureState (embeddedPureVec (ζ ^ (t : ℕ) • G) q)) n) a b) =ᵐ[μ]
      (fun G ↦ (∑ k : Fin (n + 1),
        (binomialProb n q k.1 : ℂ) •
          (symSectorIsometry r n k.1 * tensorPowMatrix (pureState (normalizedVec G)) k.1 *
            (symSectorIsometry r n k.1)ᴴ)) a b) := by
    filter_upwards [hnonzero] with G hG
    rw [hpointwise G hG]
  rw [integral_congr_ae hcongr]
  -- Move the integral inside the finite sum over `k` and the matrix products `V_{n,k} (·)
  -- V_{n,k}ᴴ`.
  have hint_pure (k : ℕ) (x y : Fin k → Fin r × Fin r) :
      Integrable (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) k x y) μ :=
    integrable_tensorPowMatrix_pureState_normalizedVec hnonzero x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, avgPureState_eq, matrixIntegral_apply]
    rw [integral_finsetSum _ fun y _ ↦
      (integrable_finsetSum _ fun x _ ↦ (hint_pure k.1 x y).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_mul_const, integral_finsetSum _ fun x _ ↦ (hint_pure k.1 x y).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ integral_const_mul _ _
  · refine Integrable.const_mul ?_ _
    simp only [Matrix.mul_apply]
    refine integrable_finsetSum _ fun y _ ↦ ?_
    exact (integrable_finsetSum _ fun x _ ↦ (hint_pure k.1 x y).const_mul _).mul_const _

/-- **Lemma 4.3 (`lem:binomial-thinning`, `eq:binomial-trace-exact`)**: exact binomial-thinning
identity for trace distance between two phase-invariant priors:
`d_tr(Φ̄_{μ₀,q}^{(n)}, Φ̄_{μ₁,q}^{(n)}) =
  ∑_{k=0}^n b_{n,q}(k) d_tr(Ψ̄_{μ₀}^{(k)}, Ψ̄_{μ₁}^{(k)})`. -/
theorem traceDistance_binomial_thinning {r n : ℕ} (hr : 0 < r) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {μ₀ μ₁ : Measure (Matrix (Fin r) (Fin r) ℂ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hnonzero₀ : ∀ᵐ G ∂μ₀, G ≠ 0) (hnonzero₁ : ∀ᵐ G ∂μ₁, G ≠ 0)
    (hphase₀ : ∀ c : ℂ, ‖c‖ = 1 → μ₀.map (fun G ↦ c • G) = μ₀)
    (hphase₁ : ∀ c : ℂ, ‖c‖ = 1 → μ₁.map (fun G ↦ c • G) = μ₁) :
    traceDistance (avgEmbeddedPureState μ₀ q n) (avgEmbeddedPureState μ₁ q n) =
      ∑ k : Fin (n + 1),
        binomialProb n q k.1 * traceDistance (avgPureState μ₀ k.1) (avgPureState μ₁ k.1) := by
  rw [orthogonal_binomial_thinning hr hq0 hq1 hnonzero₀ hphase₀,
    orthogonal_binomial_thinning hr hq0 hq1 hnonzero₁ hphase₁]
  have hsub :
      (∑ k : Fin (n + 1),
        (binomialProb n q k.1 : ℂ) •
          (symSectorIsometry r n k.1 * avgPureState μ₀ k.1 * (symSectorIsometry r n k.1)ᴴ)) -
      (∑ k : Fin (n + 1),
        (binomialProb n q k.1 : ℂ) •
          (symSectorIsometry r n k.1 * avgPureState μ₁ k.1 * (symSectorIsometry r n k.1)ᴴ)) =
      ∑ k : Fin (n + 1),
        symSectorIsometry r n k.1 *
          ((binomialProb n q k.1 : ℂ) • (avgPureState μ₀ k.1 - avgPureState μ₁ k.1)) *
          (symSectorIsometry r n k.1)ᴴ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
  unfold traceDistance
  rw [hsub, traceNorm_sum_sigma_isometry_conj
    (V := fun k : Fin (n + 1) ↦ symSectorIsometry r n k.1)
    (fun k ↦ symSectorIsometry_isometry hr (Nat.lt_succ_iff.mp k.isLt))
    (fun k l hkl ↦ symSectorIsometry_orthogonal (Fin.val_ne_of_ne hkl))]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hb_nn : 0 ≤ binomialProb n q k.1 := by
    unfold binomialProb
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
      (pow_nonneg (by linarith) _)
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb_nn]
  ring

end BinomialThinning

/-! ### Copy monotonicity, binomial Chernoff tail, and partial-trace transfer -/

section ThinningBounds

/-- **Monotonicity in copy count (`eq:k-less-m`)**: for `k ≤ m` and any two probability priors on
nonzero matrices, `d_tr(Ψ̄_{μ₀}^{(k)}, Ψ̄_{μ₁}^{(k)}) ≤ d_tr(Ψ̄_{μ₀}^{(m)}, Ψ̄_{μ₁}^{(m)})`. -/
theorem traceDistance_avgPureState_le_of_le {r k m : ℕ} (hkm : k ≤ m)
    {μ₀ μ₁ : Measure (Matrix (Fin r) (Fin r) ℂ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hnonzero₀ : ∀ᵐ G ∂μ₀, G ≠ 0) (hnonzero₁ : ∀ᵐ G ∂μ₁, G ≠ 0) :
    traceDistance (avgPureState μ₀ k) (avgPureState μ₁ k) ≤
      traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) := by
  have hpt (μ : Measure (Matrix (Fin r) (Fin r) ℂ)) [IsProbabilityMeasure μ]
      (hnonzero : ∀ᵐ G ∂μ, G ≠ 0) :
      partialTraceRight ((avgPureState μ m).submatrix
        (piSplitEquiv hkm (Fin r × Fin r)).symm (piSplitEquiv hkm (Fin r × Fin r)).symm) =
      avgPureState μ k := by
    have hint_m (x y : Fin m → Fin r × Fin r) :
        Integrable (fun G ↦ tensorPowMatrix (pureState (normalizedVec G)) m x y) μ :=
      integrable_tensorPowMatrix_pureState_normalizedVec hnonzero x y
    ext a b
    simp only [partialTraceRight_apply, Matrix.submatrix_apply, avgPureState_eq,
      matrixIntegral_apply]
    rw [← integral_finsetSum _ fun c _ ↦ hint_m _ _]
    refine integral_congr_ae ?_
    filter_upwards [hnonzero] with G hG
    have htr : (pureState (normalizedVec G)).trace = 1 :=
      (isDensityMatrix_pureState (norm_normalizedVec hG)).2
    have hstep := congrFun (congrFun
      (partialTraceRight_reindex_tensorPowMatrix_split hkm htr) a) b
    simpa [partialTraceRight_apply, Matrix.submatrix_apply] using hstep
  rw [← hpt μ₀ hnonzero₀, ← hpt μ₁ hnonzero₁]
  exact traceDistance_partialTrace_tail_le hkm (avgPureState μ₀ m) (avgPureState μ₁ m)

/-- **Binomial Chernoff upper tail (`eq:bin-tail`)**: for `0 ≤ q ≤ 1` and `n q ≤ m / 4`,
`∑_{k = m + 1}^n C(n, k) q^k (1 - q)^{n - k} ≤ (e / 4)^m`. -/
theorem binomial_upper_tail_bound {n m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hnq : (n : ℝ) * q ≤ (m : ℝ) / 4) :
    ∑ k ∈ Finset.Ioc m n, binomialProb n q k ≤ (Real.exp 1 / 4) ^ m := by
  have h1q : 0 ≤ 1 - q := by linarith
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  suffices hmul :
      (4 : ℝ) ^ m * ∑ k ∈ Finset.Ioc m n, binomialProb n q k ≤ (Real.exp 1) ^ m by
    rw [div_pow, le_div_iff₀ h4m_pos]
    linarith
  calc
    (4 : ℝ) ^ m * ∑ k ∈ Finset.Ioc m n, binomialProb n q k
      = ∑ k ∈ Finset.Ioc m n, (4 : ℝ) ^ m * binomialProb n q k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.Ioc m n, (n.choose k : ℝ) * (4 * q) ^ k * (1 - q) ^ (n - k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hmk : m ≤ k := (Finset.mem_Ioc.mp hk).1.le
        have h4le : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hmk
        unfold binomialProb
        rw [mul_pow]
        have hnn : 0 ≤ (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg h1q _)
        calc
          (4 : ℝ) ^ m * ((n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k))
            ≤ (4 : ℝ) ^ k * ((n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)) :=
              mul_le_mul_of_nonneg_right h4le hnn
          _ = (n.choose k : ℝ) * ((4 : ℝ) ^ k * q ^ k) * (1 - q) ^ (n - k) := by ring
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (4 * q) ^ k * (1 - q) ^ (n - k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ by positivity
        intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hk).2)
    _ = (4 * q + (1 - q)) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (1 + 3 * q) ^ n := by congr 1; ring
    _ ≤ (Real.exp (3 * q)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 * q)]) n
    _ = Real.exp ((n : ℝ) * (3 * q)) := (Real.exp_nat_mul (3 * q) n).symm
    _ ≤ Real.exp (m : ℝ) := by
        refine Real.exp_le_exp.mpr ?_
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    _ = (Real.exp 1) ^ m := by
        rw [← Real.exp_nat_mul, mul_one]

/-- Numerical decay constant: `e / 4 ≤ exp (-1/4)`. -/
theorem exp_one_div_four_le : Real.exp 1 / 4 ≤ Real.exp (-1 / 4) := by
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have h1 : Real.exp (5 / 4) ≤ 4 := by
    have hpow : (Real.exp (5 / 4)) ^ 4 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have h272 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlt : (Real.exp (5 / 4)) ^ 4 < (4 : ℝ) ^ 4 := by
      rw [hpow]
      have := pow_lt_pow_left₀ h272 (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
      linarith [show (2.72 : ℝ) ^ 5 < (4 : ℝ) ^ 4 by norm_num]
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  calc
    Real.exp 1 = Real.exp (-1 / 4) * Real.exp (5 / 4) := by
      rw [← Real.exp_add]; congr 1; norm_num
    _ ≤ Real.exp (-1 / 4) * 4 :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **Trace-distance bound for the `n`-copy embedded pure states (`eq:graph-trace-bound`)**:
for phase-invariant priors `μ₀, μ₁` on nonzero matrices and `n q ≤ m / 4`,
`d_tr(Φ̄_{μ₀,q}^{(n)}, Φ̄_{μ₁,q}^{(n)}) ≤ d_tr(Ψ̄_{μ₀}^{(m)}, Ψ̄_{μ₁}^{(m)}) + (e / 4)^m`. -/
theorem traceDistance_avgEmbeddedPureState_le {r m n : ℕ} (hr : 0 < r)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hnq : (n : ℝ) * q ≤ (m : ℝ) / 4)
    {μ₀ μ₁ : Measure (Matrix (Fin r) (Fin r) ℂ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hnonzero₀ : ∀ᵐ G ∂μ₀, G ≠ 0) (hnonzero₁ : ∀ᵐ G ∂μ₁, G ≠ 0)
    (hphase₀ : ∀ c : ℂ, ‖c‖ = 1 → μ₀.map (fun G ↦ c • G) = μ₀)
    (hphase₁ : ∀ c : ℂ, ‖c‖ = 1 → μ₁.map (fun G ↦ c • G) = μ₁) :
    traceDistance (avgEmbeddedPureState μ₀ q n) (avgEmbeddedPureState μ₁ q n) ≤
      traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) + (Real.exp 1 / 4) ^ m := by
  rw [traceDistance_binomial_thinning hr hq0 hq1 hnonzero₀ hnonzero₁ hphase₀ hphase₁]
  have h1q : 0 ≤ 1 - q := by linarith
  have hb_nn (k : ℕ) : 0 ≤ binomialProb n q k := by
    unfold binomialProb
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg h1q _)
  have hb_sum : ∑ k : Fin (n + 1), binomialProb n q k.1 = 1 := by
    rw [Fin.sum_univ_eq_sum_range (binomialProb n q) (n + 1)]
    have hadd := add_pow q (1 - q) n
    have h1 : (q + (1 - q)) ^ n = 1 := by simp
    rw [h1] at hadd
    rw [hadd]
    refine Finset.sum_congr rfl fun k _ ↦ by unfold binomialProb; ring
  have hdm_pure (μ : Measure (Matrix (Fin r) (Fin r) ℂ)) [IsProbabilityMeasure μ]
      (hnonzero : ∀ᵐ G ∂μ, G ≠ 0) (k : ℕ) : IsDensityMatrix (avgPureState μ k) := by
    rw [avgPureState_eq]
    refine isDensityMatrix_matrixIntegral ?_ ?_
    · intro x y
      exact integrable_tensorPowMatrix_pureState_normalizedVec hnonzero x y
    · filter_upwards [hnonzero] with G hG
      exact isDensityMatrix_tensorPowMatrix (isDensityMatrix_pureState (norm_normalizedVec hG)) k
  have htr_le1 (k : ℕ) : traceDistance (avgPureState μ₀ k) (avgPureState μ₁ k) ≤ 1 := by
    have h0 := hdm_pure μ₀ hnonzero₀ k
    have h1 := hdm_pure μ₁ hnonzero₁ k
    unfold traceDistance
    have htri : (avgPureState μ₀ k - avgPureState μ₁ k).traceNorm ≤
        (avgPureState μ₀ k).traceNorm + (avgPureState μ₁ k).traceNorm := by
      have := Matrix.traceNorm_add_le (avgPureState μ₀ k) (-avgPureState μ₁ k)
      simpa [sub_eq_add_neg, Matrix.traceNorm_neg] using this
    rw [traceNorm_eq_re_trace_of_posSemidef h0.1, h0.2,
      traceNorm_eq_re_trace_of_posSemidef h1.1, h1.2] at htri
    simp only [Complex.one_re] at htri
    linarith
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (p := fun k : Fin (n + 1) ↦ k.1 ≤ m)
    (f := fun k : Fin (n + 1) ↦
      binomialProb n q k.1 * traceDistance (avgPureState μ₀ k.1) (avgPureState μ₁ k.1))).symm
  rw [hsplit]
  have hlo :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ m),
        binomialProb n q k.1 * traceDistance (avgPureState μ₀ k.1) (avgPureState μ₁ k.1) ≤
      traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ m),
          binomialProb n q k.1 * traceDistance (avgPureState μ₀ k.1) (avgPureState μ₁ k.1)
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ m),
            binomialProb n q k.1 * traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hb_nn k.1)
          exact traceDistance_avgPureState_le_of_le (Finset.mem_filter.mp hk).2 hnonzero₀ hnonzero₁
      _ = (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ m), binomialProb n q k.1) *
            traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) := by
          refine mul_le_mul_of_nonneg_right ?_ (traceDistance_nonneg _ _)
          rw [← hb_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
            hb_nn k.1
      _ = traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) := one_mul _
  have hhi :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.1 ≤ m),
        binomialProb n q k.1 * traceDistance (avgPureState μ₀ k.1) (avgPureState μ₁ k.1) ≤
      (Real.exp 1 / 4) ^ m := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.1 ≤ m),
          binomialProb n q k.1 * traceDistance (avgPureState μ₀ k.1) (avgPureState μ₁ k.1)
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.1 ≤ m), binomialProb n q k.1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa using mul_le_mul_of_nonneg_left (htr_le1 k.1) (hb_nn k.1)
      _ = ∑ k ∈ Finset.Ioc m n, binomialProb n q k := by
          refine Finset.sum_bij (fun k _ ↦ k.1) ?_ ?_ ?_ ?_
          · intro k hk
            have hlt : m < k.1 := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
            exact Finset.mem_Ioc.mpr ⟨hlt, Nat.lt_succ_iff.mp k.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk
            rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩
            exact ⟨⟨k, Nat.lt_succ_of_le h2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
          · intro _ _; rfl
      _ ≤ (Real.exp 1 / 4) ^ m := binomial_upper_tail_bound hq0 hq1 hnq
  linarith

/-- **Partial-trace transfer to the `n`-copy embedded mixed states on `T ⊕ B`**
(`main.tex:1370-1379`). -/
theorem traceDistance_avgEmbeddedMixedState_le {r m n : ℕ} (hr : 0 < r)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hnq : (n : ℝ) * q ≤ (m : ℝ) / 4)
    {μ₀ μ₁ : Measure (Matrix (Fin r) (Fin r) ℂ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hnonzero₀ : ∀ᵐ G ∂μ₀, G ≠ 0) (hnonzero₁ : ∀ᵐ G ∂μ₁, G ≠ 0)
    (hphase₀ : ∀ c : ℂ, ‖c‖ = 1 → μ₀.map (fun G ↦ c • G) = μ₀)
    (hphase₁ : ∀ c : ℂ, ‖c‖ = 1 → μ₁.map (fun G ↦ c • G) = μ₁) :
    traceDistance (avgEmbeddedMixedState μ₀ q n) (avgEmbeddedMixedState μ₁ q n) ≤
      traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) + (Real.exp 1 / 4) ^ m := by
  have hpt (μ : Measure (Matrix (Fin r) (Fin r) ℂ)) [IsProbabilityMeasure μ]
      (hnonzero : ∀ᵐ G ∂μ, G ≠ 0) :
      partialTraceRight ((avgEmbeddedPureState μ q n).submatrix
        (piProdEquiv n (Fin r ⊕ Fin r) (Fin r)).symm
        (piProdEquiv n (Fin r ⊕ Fin r) (Fin r)).symm) =
      avgEmbeddedMixedState μ q n := by
    ext a b
    simp only [partialTraceRight_apply, Matrix.submatrix_apply, avgEmbeddedPureState,
      avgEmbeddedMixedState, matrixIntegral_apply]
    rw [← integral_finsetSum _ fun e _ ↦
      integrable_embeddedPureState_entry hr hq0 hq1 hnonzero _ _]
    refine integral_congr_ae (.of_forall fun G ↦ ?_)
    have hstep := congrFun (congrFun
      (partialTraceRight_reindex_tensorPowMatrix (pureState (embeddedPureVec G q)) n) a) b
    simpa [embeddedState_eq, partialTraceRight_apply, Matrix.submatrix_apply] using hstep
  rw [← hpt μ₀ hnonzero₀, ← hpt μ₁ hnonzero₁]
  exact (traceDistance_partialTraceRight_piProd_le n
    (avgEmbeddedPureState μ₀ q n) (avgEmbeddedPureState μ₁ q n)).trans
    (traceDistance_avgEmbeddedPureState_le hr hq0 hq1 hnq hnonzero₀ hnonzero₁ hphase₀ hphase₁)

/-- **`Fin (2 * r)`-indexed transfer** of `traceDistance_avgEmbeddedMixedState_le`. -/
theorem traceDistance_avgEmbeddedMixedStateFin_le {r m n : ℕ} (hr : 0 < r)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hnq : (n : ℝ) * q ≤ (m : ℝ) / 4)
    {μ₀ μ₁ : Measure (Matrix (Fin r) (Fin r) ℂ)}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hnonzero₀ : ∀ᵐ G ∂μ₀, G ≠ 0) (hnonzero₁ : ∀ᵐ G ∂μ₁, G ≠ 0)
    (hphase₀ : ∀ c : ℂ, ‖c‖ = 1 → μ₀.map (fun G ↦ c • G) = μ₀)
    (hphase₁ : ∀ c : ℂ, ‖c‖ = 1 → μ₁.map (fun G ↦ c • G) = μ₁) :
    traceDistance (avgEmbeddedMixedStateFin μ₀ q n) (avgEmbeddedMixedStateFin μ₁ q n) ≤
      traceDistance (avgPureState μ₀ m) (avgPureState μ₁ m) + (Real.exp 1 / 4) ^ m := by
  let e : (Fin n → Fin (2 * r)) ≃ (Fin n → Fin r ⊕ Fin r) :=
    Equiv.piCongrRight fun _ ↦ finTwoMulEquivSum r
  have hsub (μ : Measure (Matrix (Fin r) (Fin r) ℂ)) :
      avgEmbeddedMixedStateFin μ q n = (avgEmbeddedMixedState μ q n).submatrix e e := by
    ext a b
    simp only [avgEmbeddedMixedStateFin, avgEmbeddedMixedState, matrixIntegral_apply,
      Matrix.submatrix_apply, tensorPowMatrix_apply, embeddedStateFin_eq, e,
      Equiv.piCongrRight_apply, Pi.map_apply]
  rw [hsub μ₀, hsub μ₁, traceDistance_submatrix_equiv e]
  exact traceDistance_avgEmbeddedMixedState_le hr hq0 hq1 hnq hnonzero₀ hnonzero₁ hphase₀ hphase₁

end ThinningBounds

end Papers.arxiv_2608_01770


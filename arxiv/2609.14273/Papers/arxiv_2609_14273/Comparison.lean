module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14273.ReplicaCalculus
public import Papers.arxiv_2609_14273.WalshReduction

/-!
# Fourth-Order Replica Cancellation and Finite-Volume Comparison (Lemma 3 and Theorem 1)

Formalizes Section 3 and Theorem 1 of Pei (`arXiv:2609.14273`),
establishing Lemma 3, the summed fourth-order replica derivative
bound, and Theorem 1, the finite-volume signed comparison and positive multiplicative comparison.

## Main declarations

* `Papers.arxiv_2609_14273.summed_fourth_derivative_bound`: Lemma 3,
  bounding $|N^{-2} \sum_e \mathbb{E}_{\rho_s}\langle A P_{r,4}(b_e)\rangle|$ by
  $\frac{1}{2} D_{r,4} \|A\|_\infty q_s$.
* `Papers.arxiv_2609_14273.finite_volume_comparison`: Theorem 1,
  giving both the signed comparison $|\mathbb{E}_\nu\langle A\rangle - \mathbb{E}_G\langle A\rangle|
  \le C_{r,b}\|A\|_\infty(\mathbb{E}_G\langle R_{12}^2\rangle + N^{-1})$ and the multiplicative
  comparison $e^{-L_{r,b}}\mathbb{E}_G\langle A\rangle \le \mathbb{E}_\nu\langle A\rangle \le
  e^{L_{r,b}}\mathbb{E}_G\langle A\rangle$ for $A \ge 0$.

## Source correspondence

* `sk-note.tex`:
  - `\label{lem:cancellation}` (lines 304--342): `summed_fourth_derivative_bound`.
  - `\label{thm:comparison}`, `\label{eq:positive}` (lines 95--110,
    348--384): `finite_volume_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Lemma 3: Summed fourth-order replica derivative bound.
For every $r \ge 1$, $N \ge 2$, $s \in [0, 1]$, and observable $A : \Sigma_N^r \to \mathbb{R}$,
$$\left|N^{-2} \sum_{e} \mathbb{E}_{\rho_s}\langle A P_{r,4}(b_e)\rangle\right| \le
  \frac{D_{r,4}}{2} \|A\|_\infty q_s.$$ -/
theorem summed_fourth_derivative_bound {N r : ℕ} (hN : 2 ≤ N)
    (ν : ProbabilityMeasure ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (A : (Fin r → SpinConfig N) → ℝ) :
    |((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
      mixtureExpect N (r + 4) s hs0 hs1 ν (fun σ ↦
        A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
          replicaDerivativePoly r 4 (fun m ↦
            if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0))| ≤
      (replicaDerivativeBound r 4 / 2) * obsSupNorm A *
        mixtureExpect N 2 s hs0 hs1 ν (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hN
  obtain ⟨c, hc_eval, hc_sum0, hc_l1⟩ := exists_fourth_poly_coeffs r
  let S24 : Finset (Finset (Fin (r + 4))) :=
    Finset.univ.filter fun B : Finset (Fin (r + 4)) ↦ B.card = 2 ∨ B.card = 4
  have hquenched : ∀ J : Coupling N,
      |((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
        replicaExpect N (r + 4) J (fun σ ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
            replicaDerivativePoly r 4 (fun m ↦
              if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0))| ≤
      (replicaDerivativeBound r 4 / 2) * obsSupNorm A * twoReplicaOverlapSqExpect N J := by
    intro J
    have hsum_e : (∑ e : Edge N,
        replicaExpect N (r + 4) J (fun σ ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
            replicaDerivativePoly r 4 (fun m ↦
              if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0))) =
        ((N : ℝ) ^ 2 / 2) * ∑ B ∈ S24,
          c B * replicaExpect N (r + 4) J (fun σ ↦
            A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) := by
      simp_rw [replicaExpect_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ σ : Fin (r + 4) → SpinConfig N,
          (∑ e : Edge N,
            (A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              replicaDerivativePoly r 4 (fun m ↦
                if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)) *
            ∏ ℓ : Fin (r + 4), skGibbsWeight N J (σ ℓ)) =
          ((N : ℝ) ^ 2 / 2) * ∑ B ∈ S24,
            c B * ((A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) *
              ∏ ℓ : Fin (r + 4), skGibbsWeight N J (σ ℓ)) := fun σ ↦ by
        have hLHS :
            (∑ e : Edge N,
              (A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
                replicaDerivativePoly r 4 (fun m ↦
                  if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)) *
              ∏ ℓ : Fin (r + 4), skGibbsWeight N J (σ ℓ)) =
            (A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              ∏ ℓ : Fin (r + 4), skGibbsWeight N J (σ ℓ)) *
              ∑ e : Edge N, replicaDerivativePoly r 4 (fun m ↦
                if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        have hRHS :
            ((N : ℝ) ^ 2 / 2) * ∑ B ∈ S24,
              c B * ((A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) *
                ∏ ℓ : Fin (r + 4), skGibbsWeight N J (σ ℓ)) =
            (A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              ∏ ℓ : Fin (r + 4), skGibbsWeight N J (σ ℓ)) *
              (((N : ℝ) ^ 2 / 2) * ∑ B ∈ S24,
                c B * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ ↦ by ring
        rw [hLHS, hRHS]
        congr 1
        have hpoly : ∀ e : Edge N,
            replicaDerivativePoly r 4 (fun m ↦
              if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0) =
            ∑ B ∈ S24, c B * ∏ ℓ ∈ B, edgeSpinProd e (σ ℓ) := fun e ↦
          hc_eval (fun ℓ ↦ edgeSpinProd e (σ ℓ)) (fun ℓ ↦ edgeSpinProd_sq e (σ ℓ))
        simp_rw [hpoly]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sum_edge_prod_eq]
        have hcancelN : ∑ B ∈ S24,
            c B * (((∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2 - (N : ℝ)) / 2) =
            ((N : ℝ) ^ 2 / 2) * ∑ B ∈ S24,
              c B * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2 := by
          have hsub : ∀ B ∈ S24,
              c B * (((∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2 - (N : ℝ)) / 2) =
              ((N : ℝ) ^ 2 / 2) *
                (c B * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) -
              ((N : ℝ) / 2) * c B := fun B _ ↦ by
            field_simp [hNpos.ne']
          rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hc_sum0]
          ring
        rw [hcancelN]
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      simp only [Finset.mul_sum]
    rw [hsum_e, ← mul_assoc]
    have hpref : ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 2 / 2) = 1 / 2 := by
      field_simp [hNpos.ne']
    rw [hpref, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ B ∈ S24,
            c B * replicaExpect N (r + 4) J (fun σ ↦
              A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2)|
        ≤ (1 / 2 : ℝ) * ∑ B ∈ S24,
            |c B| * |replicaExpect N (r + 4) J (fun σ ↦
              A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
                ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2)| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun B _ ↦ by rw [abs_mul])
      _ ≤ (1 / 2 : ℝ) * ∑ B ∈ S24,
            |c B| * (obsSupNorm A * twoReplicaOverlapSqExpect N J) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B hB ↦ ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hB_card : B.card = 2 ∨ B.card = 4 := (Finset.mem_filter.mp hB).2
          calc |replicaExpect N (r + 4) J (fun σ ↦
                  A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
                    ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2)|
              ≤ replicaExpect N (r + 4) J (fun σ ↦
                  obsSupNorm A *
                    ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) := by
                rw [replicaExpect_def, replicaExpect_def]
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
                rw [abs_mul,
                  abs_of_nonneg (Finset.prod_nonneg fun ℓ _ ↦ (skGibbsWeight_pos N J (σ ℓ)).le)]
                refine mul_le_mul_of_nonneg_right ?_
                  (Finset.prod_nonneg fun ℓ _ ↦ (skGibbsWeight_pos N J (σ ℓ)).le)
                have hsq_nonneg :
                    0 ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2 := sq_nonneg _
                rw [abs_mul, abs_of_nonneg hsq_nonneg]
                exact mul_le_mul_of_nonneg_right (abs_apply_le_obsSupNorm A _) hsq_nonneg
            _ = obsSupNorm A * replicaExpect N (r + 4) J (fun σ ↦
                  ((N : ℝ)⁻¹ * ∑ i : Fin N, ∏ ℓ ∈ B, isingSpin (σ ℓ i)) ^ 2) :=
                replicaExpect_smul N (r + 4) J _ _
            _ ≤ obsSupNorm A * twoReplicaOverlapSqExpect N J :=
                mul_le_mul_of_nonneg_left (replicaExpect_subsetOverlapSq_le J B hB_card)
                  (obsSupNorm_nonneg A)
      _ = (1 / 2 : ℝ) * (∑ B ∈ S24, |c B|) * (obsSupNorm A * twoReplicaOverlapSqExpect N J) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 2 : ℝ) * replicaDerivativeBound r 4 *
            (obsSupNorm A * twoReplicaOverlapSqExpect N J) := by
          gcongr
          exact mul_nonneg (obsSupNorm_nonneg A) (twoReplicaOverlapSqExpect_nonneg N J)
      _ = (replicaDerivativeBound r 4 / 2) * obsSupNorm A * twoReplicaOverlapSqExpect N J := by
          ring
  let μ_prod : Measure (Coupling N) :=
    ((iidDisorder N (mixtureLaw s hs0 hs1 ν) : ProbabilityMeasure (Coupling N)) :
      Measure (Coupling N))
  have hint_e : ∀ e : Edge N,
      Integrable (fun J : Coupling N ↦
        replicaExpect N (r + 4) J (fun σ ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
            replicaDerivativePoly r 4 (fun m ↦
              if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0))) μ_prod := fun e ↦
    Integrable.of_bound (continuous_replicaExpect N (r + 4) _).aestronglyMeasurable
      (obsSupNorm _) (ae_of_all _ fun J ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N (r + 4) J _)
  have hint_q : Integrable (fun J : Coupling N ↦ twoReplicaOverlapSqExpect N J) μ_prod :=
    Integrable.of_bound (continuous_replicaExpect N 2 _).aestronglyMeasurable
      1 (ae_of_all _ fun J ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (twoReplicaOverlapSqExpect_nonneg N J)]
        exact twoReplicaOverlapSqExpect_le_one N J)
  have hrew_lhs : ((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
      mixtureExpect N (r + 4) s hs0 hs1 ν (fun σ ↦
        A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
          replicaDerivativePoly r 4 (fun m ↦
            if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)) =
      ∫ J : Coupling N, ((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
        replicaExpect N (r + 4) J (fun σ ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
            replicaDerivativePoly r 4 (fun m ↦
              if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)) ∂μ_prod := by
    simp_rw [mixtureExpect_def]
    rw [← integral_finset_sum_real _ _ (fun e _ ↦ hint_e e), ← integral_const_mul]
  rw [hrew_lhs]
  calc |∫ J : Coupling N, ((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
          replicaExpect N (r + 4) J (fun σ ↦
            A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              replicaDerivativePoly r 4 (fun m ↦
                if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)) ∂μ_prod|
      ≤ ∫ J : Coupling N, |((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
          replicaExpect N (r + 4) J (fun σ ↦
            A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
              replicaDerivativePoly r 4 (fun m ↦
                if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0))| ∂μ_prod :=
        abs_integral_le_integral_abs
    _ ≤ ∫ J : Coupling N,
          (replicaDerivativeBound r 4 / 2) * obsSupNorm A * twoReplicaOverlapSqExpect N J
          ∂μ_prod :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hint_q.const_mul _) (ae_of_all _ hquenched)
    _ = (replicaDerivativeBound r 4 / 2) * obsSupNorm A *
          mixtureExpect N 2 s hs0 hs1 ν (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2) := by
        dsimp only [μ_prod]
        rw [integral_const_mul, mixtureExpect_def]
        simp_rw [twoReplicaOverlapSqExpect_def]

private theorem continuous_singleEdgeExpect_pair (N r : ℕ) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) :
    Continuous (fun p : Coupling N × ℝ ↦ singleEdgeExpect N r p.1 e A p.2) := by
  change Continuous (fun p : Coupling N × ℝ ↦ replicaExpect N r (Function.update p.1 e p.2) A)
  refine (continuous_replicaExpect N r A).comp (continuous_pi fun e' ↦ ?_)
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self]
    exact continuous_snd
  · simp only [Function.update_of_ne he]
    exact (continuous_apply e').comp continuous_fst

private theorem continuous_iteratedDeriv4_singleEdgeExpect_pair (N r : ℕ) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) :
    Continuous (fun p : Coupling N × ℝ ↦ iteratedDeriv 4 (singleEdgeExpect N r p.1 e A) p.2) := by
  have heq :
      (fun p : Coupling N × ℝ ↦ iteratedDeriv 4 (singleEdgeExpect N r p.1 e A) p.2) =
      fun p : Coupling N × ℝ ↦
        ((Real.sqrt N)⁻¹) ^ 4 * replicaExpect N (r + 4) (Function.update p.1 e p.2) (fun σ ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
            replicaDerivativePoly r 4 fun m ↦
              if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0) := by
    ext p
    exact iteratedDeriv_singleEdgeExpect N r 4 p.1 e A p.2
  rw [heq]
  refine continuous_const.mul ((continuous_replicaExpect N (r + 4) _).comp
    (continuous_pi fun e' ↦ ?_))
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self]
    exact continuous_snd
  · simp only [Function.update_of_ne he]
    exact (continuous_apply e').comp continuous_fst

private lemma singleEdge_iteratedDeriv_bound {N r : ℕ} (k : ℕ) (J : Coupling N) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) (x : ℝ) :
    |iteratedDeriv k (singleEdgeExpect N r J e A) x| ≤
      ((Real.sqrt N)⁻¹) ^ k * replicaDerivativeBound r k * obsSupNorm A := by
  have ha_nonneg : 0 ≤ ((Real.sqrt N)⁻¹) ^ k := by positivity
  rw [iteratedDeriv_singleEdgeExpect, abs_mul, abs_of_nonneg ha_nonneg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ha_nonneg
  calc |replicaExpect N (r + k) (singleEdgeCoupling J e x) _|
      ≤ obsSupNorm (fun σ : Fin (r + k) → SpinConfig N ↦
          A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right k ℓ.2⟩) *
            replicaDerivativePoly r k fun m ↦
              if hm : m < r + k then edgeSpinProd e (σ ⟨m, hm⟩) else 0) :=
        abs_replicaExpect_le_obsSupNorm N (r + k) _ _
    _ ≤ replicaDerivativeBound r k * obsSupNorm A := by
        rw [obsSupNorm_def]
        refine Finset.sup'_le _ _ fun σ _ ↦ ?_
        rw [abs_mul, mul_comm]
        refine mul_le_mul (abs_replicaDerivativePoly_le fun m hm ↦ ?_)
          (abs_apply_le_obsSupNorm A _) (abs_nonneg _) (replicaDerivativeBound_nonneg r k)
        rw [dite_eq_left hm]
        exact abs_edgeSpinProd_le_one e _

private lemma singleEdge_fourth_moment_bound {N r : ℕ} {b : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : IsBoundedSymmetricUnitVar b ν) (J : Coupling N) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) :
    |((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
      (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) -
      (fourthCumulant ν / 24) * iteratedDeriv 4 (singleEdgeExpect N r J e A) 0| ≤
    ((Real.sqrt N)⁻¹) ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A *
      ((max b 1) ^ 6 + 15) / 720 := by
  let a : ℝ := (Real.sqrt N)⁻¹
  let bpos : ℝ := max b 1
  have hb_eq : bpos = b := max_eq_left hν.1
  let g := singleEdgeExpect N r J e A
  let P5 : ℝ → ℝ := fun x ↦
    ∑ k ∈ Finset.range 6, iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ)
  have hrem5 : ∀ x : ℝ,
      |g x - P5 x| ≤ a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * |x| ^ 6 / 720 :=
    fun x ↦ by
      obtain ⟨x', _, hlag⟩ := exists_taylor_zero_remainder_bound
        (contDiff_singleEdgeExpect N r J e A) 5 x
      have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num
      rw [hfac6] at hlag
      calc |g x - P5 x|
          ≤ |iteratedDeriv 6 g x'| * |x| ^ 6 / 720 := hlag
        _ ≤ (a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A) * |x| ^ 6 / 720 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (singleEdge_iteratedDeriv_bound 6 J e A x')
                (by positivity))
              (by norm_num)
  have h_int_nu : ∀ k ≤ 5,
      Integrable (fun x : ℝ ↦ iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ))
        (ν : Measure ℝ) := fun k _ ↦ by
    refine ((Integrable.of_bound (continuous_pow k).aestronglyMeasurable (b ^ k) ?_).const_mul
      _).div_const _
    filter_upwards [hν.2.2.1] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k
  have h_int_g : ∀ k ≤ 5,
      Integrable (fun x : ℝ ↦ iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ))
        (gaussianReal 0 1) := fun k _ ↦ by
    have hmem : MemLp (fun x : ℝ ↦ x) (k : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal k
    have hpow : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) :=
      Integrable.mono' hmem.integrable_norm_pow' (continuous_pow k).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp only [Real.norm_eq_abs, abs_pow, le_refl])
    exact (hpow.const_mul _).div_const _
  have hP5_diff : (∫ x : ℝ, P5 x ∂(ν : Measure ℝ)) - (∫ x : ℝ, P5 x ∂gaussianReal 0 1) =
      (fourthCumulant ν / 24) * iteratedDeriv 4 g 0 := by
    dsimp only [P5]
    rw [integral_finset_sum_real _ _ fun k hk ↦
        h_int_nu k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      integral_finset_sum_real _ _ fun k hk ↦
        h_int_g k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      integral_div, integral_const_mul, pow_zero, pow_one, integral_const,
      probReal_univ, one_smul, integral_id_gaussianReal]
    have hm1_nu : ∫ x : ℝ, x ∂(ν : Measure ℝ) = 0 := by
      simpa using hν.integral_pow_odd_eq_zero (by decide : Odd 1)
    have hm2_nu : ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) = 1 := hν.2.2.2
    have hm3_nu : ∫ x : ℝ, x ^ 3 ∂(ν : Measure ℝ) = 0 :=
      hν.integral_pow_odd_eq_zero (by decide : Odd 3)
    have hm5_nu : ∫ x : ℝ, x ^ 5 ∂(ν : Measure ℝ) = 0 :=
      hν.integral_pow_odd_eq_zero (by decide : Odd 5)
    have hm2_g : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 :=
      integral_pow_gaussianReal_zero_one 2 (by decide)
    have hm3_g : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 :=
      integral_pow_gaussianReal_zero_one 3 (by decide)
    have hm4_g : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 :=
      integral_pow_gaussianReal_zero_one 4 (by decide)
    have hm5_g : ∫ x : ℝ, x ^ 5 ∂gaussianReal 0 1 = 0 :=
      integral_pow_gaussianReal_zero_one 5 (by decide)
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hm1_nu, hm2_nu, hm3_nu, hm5_nu, hm2_g, hm3_g, hm4_g, hm5_g, hfac4, fourthCumulant_def]
    norm_num
    ring
  have hg_int_nu : Integrable g (ν : Measure ℝ) :=
    Integrable.of_bound (contDiff_singleEdgeExpect N r J e A).continuous.aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
  have hg_int_g : Integrable g (gaussianReal 0 1) :=
    Integrable.of_bound (contDiff_singleEdgeExpect N r J e A).continuous.aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
  have hP5_int_nu : Integrable P5 (ν : Measure ℝ) :=
    integrable_finset_sum_real _ _ fun k hk ↦
      h_int_nu k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP5_int_g : Integrable P5 (gaussianReal 0 1) :=
    integrable_finset_sum_real _ _ fun k hk ↦
      h_int_g k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hrew : ((∫ x : ℝ, g x ∂(ν : Measure ℝ)) - (∫ x : ℝ, g x ∂gaussianReal 0 1)) -
      (fourthCumulant ν / 24) * iteratedDeriv 4 g 0 =
      (∫ x : ℝ, (g x - P5 x) ∂(ν : Measure ℝ)) -
        (∫ x : ℝ, (g x - P5 x) ∂gaussianReal 0 1) := by
    rw [integral_sub hg_int_nu hP5_int_nu, integral_sub hg_int_g hP5_int_g, ← hP5_diff]
    ring
  rw [hrew]
  have hb_nu : |∫ x : ℝ, (g x - P5 x) ∂(ν : Measure ℝ)| ≤
      a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * bpos ^ 6 / 720 := by
    calc |∫ x : ℝ, (g x - P5 x) ∂(ν : Measure ℝ)|
        ≤ ∫ x : ℝ, |g x - P5 x| ∂(ν : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * bpos ^ 6 / 720
            ∂(ν : Measure ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) ?_
          filter_upwards [hν.2.2.1] with x hx
          have habs_x : |x| ≤ bpos := (abs_le.mpr hx).trans (hb_eq ▸ le_rfl)
          refine (hrem5 x).trans ?_
          have hobs : 0 ≤ obsSupNorm A := obsSupNorm_nonneg A
          have hD6 : 0 ≤ replicaDerivativeBound r 6 := replicaDerivativeBound_nonneg r 6
          gcongr
      _ = a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * bpos ^ 6 / 720 := by simp
  have hb_g : |∫ x : ℝ, (g x - P5 x) ∂gaussianReal 0 1| ≤
      a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * 15 / 720 := by
    have hint_x6 : Integrable (fun x : ℝ ↦ x ^ 6) (gaussianReal 0 1) := by
      have hmem : MemLp (fun x : ℝ ↦ x) (6 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 6
      exact Integrable.mono' hmem.integrable_norm_pow' (continuous_pow 6).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simp only [Real.norm_eq_abs, abs_pow, le_refl])
    calc |∫ x : ℝ, (g x - P5 x) ∂gaussianReal 0 1|
        ≤ ∫ x : ℝ, |g x - P5 x| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * x ^ 6 / 720
            ∂gaussianReal 0 1 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((hint_x6.const_mul _).div_const _) (ae_of_all _ fun x ↦ ?_)
          have h6eq : x ^ 6 = |x| ^ 6 := (Even.pow_abs (by decide : Even 6) x).symm
          dsimp only
          rw [h6eq]
          exact hrem5 x
      _ = a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A *
            (∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1) / 720 := by
          rw [integral_div, integral_const_mul]
      _ = a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * 15 / 720 := by
          rw [integral_pow_gaussianReal_zero_one 6 (by decide)]
          simp only
  calc |(∫ x : ℝ, (g x - P5 x) ∂(ν : Measure ℝ)) -
          (∫ x : ℝ, (g x - P5 x) ∂gaussianReal 0 1)|
      ≤ |∫ x : ℝ, (g x - P5 x) ∂(ν : Measure ℝ)| +
          |∫ x : ℝ, (g x - P5 x) ∂gaussianReal 0 1| := abs_sub _ _
    _ ≤ a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * bpos ^ 6 / 720 +
          a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * 15 / 720 :=
        add_le_add hb_nu hb_g
    _ = a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * (bpos ^ 6 + 15) / 720 := by ring

private lemma singleEdge_fourth_deriv_restore {N r : ℕ} {b : ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : IsBoundedSymmetricUnitVar b ν) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (J : Coupling N) (e : Edge N) (A : (Fin r → SpinConfig N) → ℝ) :
    |(∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
        ∂(mixtureLaw s hs0 hs1 ν : Measure ℝ)) -
      iteratedDeriv 4 (singleEdgeExpect N r J e A) 0| ≤
    (1 / 2 : ℝ) * ((Real.sqrt N)⁻¹) ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by
  let a : ℝ := (Real.sqrt N)⁻¹
  let d4 := iteratedDeriv 4 (singleEdgeExpect N r J e A)
  let B4 : (Fin (r + 4) → SpinConfig N) → ℝ := fun σ ↦
    A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
      replicaDerivativePoly r 4 fun m ↦
        if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0
  have hd4_eq : d4 = fun x : ℝ ↦ a ^ 4 * singleEdgeExpect N (r + 4) J e B4 x :=
    funext fun x ↦ iteratedDeriv_singleEdgeExpect N r 4 J e A x
  have hd4_smooth : ContDiff ℝ ⊤ d4 :=
    hd4_eq ▸ (contDiff_const.mul (contDiff_singleEdgeExpect N (r + 4) J e B4))
  have hd4_iter : ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv m d4 x = iteratedDeriv (4 + m) (singleEdgeExpect N r J e A) x := by
    intro m
    induction m with
    | zero => intro x; simp [d4, iteratedDeriv_zero]
    | succ m ih =>
      intro x
      have hfun : iteratedDeriv m d4 = iteratedDeriv (4 + m) (singleEdgeExpect N r J e A) :=
        funext ih
      rw [iteratedDeriv_succ, hfun, ← iteratedDeriv_succ, Nat.add_assoc]
  have hrem1 : ∀ x : ℝ,
      |d4 x - (d4 0 + iteratedDeriv 1 d4 0 * x)| ≤
        (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * x ^ 2 := fun x ↦ by
    obtain ⟨x', _, hlag⟩ := exists_taylor_zero_remainder_bound hd4_smooth 1 x
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      pow_zero, pow_one, mul_one, div_one] at hlag
    have hd4_2 : |iteratedDeriv 2 d4 x'| ≤
        a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by
      rw [hd4_iter 2 x']
      exact singleEdge_iteratedDeriv_bound 6 J e A x'
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |d4 x - (d4 0 + iteratedDeriv 1 d4 0 * x)|
        ≤ |iteratedDeriv 2 d4 x'| * |x| ^ 2 / 2 := hlag
      _ ≤ (a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A) * x ^ 2 / 2 := by
          rw [hsq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd4_2 (sq_nonneg x)) (by norm_num)
      _ = (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * x ^ 2 := by ring
  have hd4_int_nu : Integrable d4 (ν : Measure ℝ) :=
    Integrable.of_bound hd4_smooth.continuous.aestronglyMeasurable
      (a ^ 4 * replicaDerivativeBound r 4 * obsSupNorm A)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact singleEdge_iteratedDeriv_bound 4 J e A x)
  have hd4_int_g : Integrable d4 (gaussianReal 0 1) :=
    Integrable.of_bound hd4_smooth.continuous.aestronglyMeasurable
      (a ^ 4 * replicaDerivativeBound r 4 * obsSupNorm A)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact singleEdge_iteratedDeriv_bound 4 J e A x)
  have hlin_int_nu : Integrable (fun x : ℝ ↦ d4 0 + iteratedDeriv 1 d4 0 * x)
      (ν : Measure ℝ) := by
    refine (integrable_const _).add
      ((Integrable.of_bound continuous_id.aestronglyMeasurable b ?_).const_mul _)
    filter_upwards [hν.2.2.1] with x hx
    rw [Real.norm_eq_abs]; exact abs_le.mpr hx
  have hlin_int_g : Integrable (fun x : ℝ ↦ d4 0 + iteratedDeriv 1 d4 0 * x)
      (gaussianReal 0 1) :=
    (integrable_const _).add ((memLp_id_gaussianReal 1).integrable (by norm_num) |>.const_mul _)
  have hlin_nu : ∫ x : ℝ, (d4 0 + iteratedDeriv 1 d4 0 * x) ∂(ν : Measure ℝ) = d4 0 := by
    rw [integral_add (integrable_const _)
        ((Integrable.of_bound continuous_id.aestronglyMeasurable b (by
          filter_upwards [hν.2.2.1] with x hx
          rw [Real.norm_eq_abs]; exact abs_le.mpr hx)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hm1 : ∫ x : ℝ, x ∂(ν : Measure ℝ) = 0 := by
      simpa using hν.integral_pow_odd_eq_zero (by decide : Odd 1)
    rw [hm1, mul_zero, add_zero]
  have hlin_g : ∫ x : ℝ, (d4 0 + iteratedDeriv 1 d4 0 * x) ∂gaussianReal 0 1 = d4 0 := by
    have h1 : ∫ x : ℝ, d4 0 ∂gaussianReal 0 1 = d4 0 := by
      rw [integral_const, probReal_univ, one_smul]
    have h2 : ∫ x : ℝ, iteratedDeriv 1 d4 0 * x ∂gaussianReal 0 1 = 0 := by
      rw [integral_const_mul]
      have hm1_g : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
      rw [hm1_g, mul_zero]
    rw [integral_add (f := fun _ : ℝ ↦ d4 0) (g := fun x : ℝ ↦ iteratedDeriv 1 d4 0 * x)
      (integrable_const _)
      ((memLp_id_gaussianReal 1).integrable (by norm_num) |>.const_mul _), h1, h2, add_zero]
  have hx2_nu : Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) := by
    refine Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (b ^ 2) ?_
    filter_upwards [hν.2.2.1] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
  have hx2_g : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    have hmem : MemLp (fun x : ℝ ↦ x) (2 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal 2
    exact Integrable.mono' hmem.integrable_norm_pow' (continuous_pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp only [Real.norm_eq_abs, abs_pow, sq_abs, le_refl])
  have hb_nu : |(∫ x : ℝ, d4 x ∂(ν : Measure ℝ)) - d4 0| ≤
      (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by
    rw [← hlin_nu, ← integral_sub hd4_int_nu hlin_int_nu]
    calc |∫ x : ℝ, (d4 x - (d4 0 + iteratedDeriv 1 d4 0 * x)) ∂(ν : Measure ℝ)|
        ≤ ∫ x : ℝ, |d4 x - (d4 0 + iteratedDeriv 1 d4 0 * x)| ∂(ν : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * x ^ 2
            ∂(ν : Measure ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hx2_nu.const_mul _) (ae_of_all _ hrem1)
      _ = (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by
          rw [integral_const_mul, hν.2.2.2, mul_one]
  have hb_g : |(∫ x : ℝ, d4 x ∂gaussianReal 0 1) - d4 0| ≤
      (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by
    rw [← hlin_g, ← integral_sub hd4_int_g hlin_int_g]
    calc |∫ x : ℝ, (d4 x - (d4 0 + iteratedDeriv 1 d4 0 * x)) ∂gaussianReal 0 1|
        ≤ ∫ x : ℝ, |d4 x - (d4 0 + iteratedDeriv 1 d4 0 * x)| ∂gaussianReal 0 1 :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * x ^ 2
            ∂gaussianReal 0 1 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hx2_g.const_mul _) (ae_of_all _ hrem1)
      _ = (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by
          rw [integral_const_mul, integral_pow_gaussianReal_zero_one 2 (by decide)]
          simp only [mul_one]
  rw [mixtureLaw_def, integral_add_measure (hd4_int_g.smul_measure ENNReal.ofReal_ne_top)
    (hd4_int_nu.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hs1),
    ENNReal.toReal_ofReal hs0, smul_eq_mul, smul_eq_mul]
  have hconv : (1 - s) * (∫ x : ℝ, d4 x ∂gaussianReal 0 1) +
      s * (∫ x : ℝ, d4 x ∂(ν : Measure ℝ)) - d4 0 =
      (1 - s) * ((∫ x : ℝ, d4 x ∂gaussianReal 0 1) - d4 0) +
      s * ((∫ x : ℝ, d4 x ∂(ν : Measure ℝ)) - d4 0) := by ring
  rw [hconv]
  calc |(1 - s) * ((∫ x : ℝ, d4 x ∂gaussianReal 0 1) - d4 0) +
          s * ((∫ x : ℝ, d4 x ∂(ν : Measure ℝ)) - d4 0)|
      ≤ (1 - s) * |(∫ x : ℝ, d4 x ∂gaussianReal 0 1) - d4 0| +
          s * |(∫ x : ℝ, d4 x ∂(ν : Measure ℝ)) - d4 0| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)]
        · rw [abs_mul, abs_of_nonneg hs0]
    _ ≤ (1 - s) * ((1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A) +
          s * ((1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A) :=
        add_le_add (mul_le_mul_of_nonneg_left hb_g (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left hb_nu hs0)
    _ = (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A := by ring

private lemma marginal_fourth_deriv_eq (N r : ℕ) (e : Edge N) (A : (Fin r → SpinConfig N) → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ J : Coupling N,
      (∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x ∂μ)
      ∂(Measure.pi fun _ : Edge N ↦ μ)) =
    ((Real.sqrt N)⁻¹) ^ 4 * ∫ J : Coupling N,
      replicaExpect N (r + 4) J (fun σ ↦
        A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
          replicaDerivativePoly r 4 (fun m ↦
            if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0))
      ∂(Measure.pi fun _ : Edge N ↦ μ) := by
  let a : ℝ := (Real.sqrt N)⁻¹
  let B4_obs : (Fin (r + 4) → SpinConfig N) → ℝ := fun σ ↦
    A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
      replicaDerivativePoly r 4 (fun m ↦
        if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)
  let B_e : Coupling N → ℝ := fun J ↦ replicaExpect N (r + 4) J B4_obs
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Edge N ↦ ℝ) (fun e' : Edge N ↦ e' = e)
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Edge N ↦ μ) (fun e' : Edge N ↦ e' = e)
  have hsplit_cont : Continuous
      (fun q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ) ↦
        eSplit.symm q) :=
    continuous_pi fun e' ↦ by
      by_cases he : e' = e
      · subst he
        have happ : (fun q : ({e'' : Edge N // e'' = e'} → ℝ) × ({e'' : Edge N // e'' ≠ e'} → ℝ) ↦
            eSplit.symm q e') = fun q ↦ q.1 ⟨e', rfl⟩ := by
          ext q; simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd]
        rw [happ]
        exact (continuous_apply (⟨e', rfl⟩ : {e'' : Edge N // e'' = e'})).comp continuous_fst
      · have happ : (fun q : ({e'' : Edge N // e'' = e} → ℝ) × ({e'' : Edge N // e'' ≠ e} → ℝ) ↦
            eSplit.symm q e') = fun q ↦ q.2 ⟨e', he⟩ := by
          ext q; simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, he]
        rw [happ]
        exact (continuous_apply (⟨e', he⟩ : {e'' : Edge N // e'' ≠ e})).comp continuous_snd
  rw [← hmp.symm.integral_comp'
      (g := fun J : Edge N → ℝ ↦
        ∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x ∂μ),
    ← hmp.symm.integral_comp' (g := B_e)]
  have hrew_q : ∀ q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ),
      (∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r (eSplit.symm q) e A) x ∂μ) =
      a ^ 4 * ∫ x : ℝ, B_e (eSplit.symm (fun _ ↦ x, q.2)) ∂μ := fun q ↦ by
    have hpt : ∀ x : ℝ,
        iteratedDeriv 4 (singleEdgeExpect N r (eSplit.symm q) e A) x =
        a ^ 4 * B_e (eSplit.symm (fun _ ↦ x, q.2)) := fun x ↦ by
      rw [iteratedDeriv_singleEdgeExpect]
      congr 1
      dsimp only [B_e]
      congr 1
      ext e'
      by_cases he : e' = e
      · subst he; simp [singleEdgeCoupling_def, eSplit, MeasurableEquiv.piEquivPiSubtypeProd]
      · simp [singleEdgeCoupling_def, Function.update_of_ne he]
        simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, he]
    simp_rw [hpt, integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ hrew_q)]
  have hf_cont : Continuous B_e := continuous_replicaExpect N (r + 4) B4_obs
  have hf_bound : ∀ J : Coupling N, |B_e J| ≤ obsSupNorm B4_obs := fun J ↦
    abs_replicaExpect_le_obsSupNorm N (r + 4) J B4_obs
  let μ_split : Measure (({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ)) :=
    (@Measure.pi {e' : Edge N // e' = e} _ (Subtype.fintype fun e' ↦ e' = e) _ fun _ ↦ μ).prod
      (Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ)
  have hint1 : Integrable
      (fun q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ) ↦
        a ^ 4 * ∫ x : ℝ, B_e (eSplit.symm (fun _ ↦ x, q.2)) ∂μ) μ_split := by
    have hcont_in : Continuous (fun q₂ : {e' : Edge N // e' ≠ e} → ℝ ↦
        ∫ x : ℝ, B_e (eSplit.symm (fun _ ↦ x, q₂)) ∂μ) :=
      MeasureTheory.continuous_of_dominated
        (fun q₂ ↦ (hf_cont.comp (hsplit_cont.comp
          (Continuous.prodMk (continuous_pi fun _ ↦ continuous_id)
            continuous_const))).aestronglyMeasurable)
        (fun q₂ ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact hf_bound _)
        (integrable_const _)
        (ae_of_all _ fun x ↦ hf_cont.comp (hsplit_cont.comp
          (Continuous.prodMk (continuous_pi fun _ ↦ continuous_const)
            continuous_id)))
    refine Integrable.of_bound
      ((hcont_in.comp continuous_snd).const_mul _).aestronglyMeasurable
      (a ^ 4 * obsSupNorm B4_obs) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ x : ℝ, B_e (eSplit.symm (fun _ ↦ x, q.2)) ∂μ|
        ≤ ∫ x : ℝ, |B_e (eSplit.symm (fun _ ↦ x, q.2))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, obsSupNorm B4_obs ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun _ ↦ hf_bound _)
      _ = obsSupNorm B4_obs := by simp
  have hint2 : Integrable
      (fun q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ) ↦
        B_e (eSplit.symm q)) μ_split :=
    Integrable.of_bound (hf_cont.comp hsplit_cont).aestronglyMeasurable
      (obsSupNorm B4_obs) (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hf_bound _)
  rw [integral_prod _ hint1, integral_prod _ hint2]
  simp_rw [integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  dsimp only [a]
  congr 1
  have hmap1 : (Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ).map
      (fun q₁ : {e' : Edge N // e' = e} → ℝ ↦ q₁ ⟨e, rfl⟩) = μ :=
    (measurePreserving_piUnique (fun _ : {e' : Edge N // e' = e} ↦ μ)).map_eq
  have hinner_q₂ : ∀ q₂ : {e' : Edge N // e' ≠ e} → ℝ,
      (∫ x : ℝ, B_e (eSplit.symm (fun _ ↦ x, q₂)) ∂μ) =
      ∫ q₁ : {e' : Edge N // e' = e} → ℝ, B_e (eSplit.symm (q₁, q₂))
        ∂(@Measure.pi {e' : Edge N // e' = e} _ (Subtype.fintype fun e' ↦ e' = e) _ fun _ ↦ μ) :=
    fun q₂ ↦ by
      have hft_eq : (Subtype.fintype fun e' : Edge N ↦ e' = e) = Fintype.subtypeEq e :=
        Subsingleton.elim _ _
      rw [hft_eq]
      have hfm_inner : AEStronglyMeasurable (fun x : ℝ ↦ B_e (eSplit.symm (fun _ ↦ x, q₂)))
          ((@Measure.pi {e' : Edge N // e' = e} _
              (Fintype.subtypeEq e) _ fun _ ↦ μ).map
            (fun q₁ : {e' : Edge N // e' = e} → ℝ ↦ q₁ ⟨e, rfl⟩)) :=
        (hf_cont.comp (hsplit_cont.comp
          (Continuous.prodMk (continuous_pi fun _ ↦ continuous_id)
            continuous_const))).aestronglyMeasurable
      have hmap_int :
          (∫ x : ℝ, B_e (eSplit.symm (fun _ ↦ x, q₂))
            ∂((@Measure.pi {e' : Edge N // e' = e} _
                (Fintype.subtypeEq e) _ fun _ ↦ μ).map
              (fun q₁ : {e' : Edge N // e' = e} → ℝ ↦ q₁ ⟨e, rfl⟩))) =
          ∫ q₁ : {e' : Edge N // e' = e} → ℝ, B_e (eSplit.symm (fun _ ↦ q₁ ⟨e, rfl⟩, q₂))
            ∂(@Measure.pi {e' : Edge N // e' = e} _
                (Fintype.subtypeEq e) _ fun _ ↦ μ) :=
        integral_map
          (μ := @Measure.pi {e' : Edge N // e' = e} _
            (Fintype.subtypeEq e) _ fun _ ↦ μ)
          (measurable_pi_apply (⟨e, rfl⟩ : {e' : Edge N // e' = e})).aemeasurable
          hfm_inner
      rw [hmap1] at hmap_int
      rw [hmap_int]
      refine integral_congr_ae (ae_of_all _ fun q₁ ↦ ?_)
      exact congrArg (fun q₁' ↦ B_e (eSplit.symm (q₁', q₂)))
        (funext fun ⟨e', he'⟩ ↦ by subst he'; rfl)
  rw [integral_congr_ae (ae_of_all _ hinner_q₂)]
  have hint2_swap : Integrable
      (Function.uncurry fun (q₂ : {e' : Edge N // e' ≠ e} → ℝ) (q₁ : {e' : Edge N // e' = e} → ℝ) ↦
        B_e (eSplit.symm (q₁, q₂)))
      ((Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ).prod
        (@Measure.pi {e' : Edge N // e' = e} _ (Subtype.fintype fun e' ↦ e' = e) _ fun _ ↦ μ)) :=
    Integrable.of_bound
      (hf_cont.comp (hsplit_cont.comp (continuous_snd.prodMk continuous_fst))).aestronglyMeasurable
      (obsSupNorm B4_obs)
      (ae_of_all _ fun q ↦ by simpa [Function.uncurry, Real.norm_eq_abs] using hf_bound _)
  rw [integral_integral_swap hint2_swap]

private lemma mixtureExpect_deriv_bound {N r : ℕ} (hN : 2 ≤ N) {b L_2b : ℝ}
    (hL_2b_nonneg : 0 ≤ L_2b)
    {ν : ProbabilityMeasure ℝ} (hν : IsBoundedSymmetricUnitVar b ν)
    (hpos_2b : ∀ (A : (Fin 2 → SpinConfig N) → ℝ), (∀ σ, 0 ≤ A σ) →
      ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        Real.exp (-L_2b * s) * mixtureExpect N 2 0 le_rfl zero_le_one ν A ≤
          mixtureExpect N 2 s hs0 hs1 ν A ∧
        mixtureExpect N 2 s hs0 hs1 ν A ≤
          Real.exp (L_2b * s) * mixtureExpect N 2 0 le_rfl zero_le_one ν A)
    (A : (Fin r → SpinConfig N) → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then mixtureExpect N r s hs.1 hs.2 ν A else 0) t| ≤
      max (((max b 1 ^ 4 + 3) * replicaDerivativeBound r 4 / 48) * Real.exp L_2b)
        (replicaDerivativeBound r 6 * (max b 1 ^ 6 + 15) / 1440 +
          (max b 1 ^ 4 + 3) * replicaDerivativeBound r 6 / 96) *
      obsSupNorm A *
      ((∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) +
        (N : ℝ)⁻¹) := by
  let bpos : ℝ := max b 1
  have hbpos : 1 ≤ bpos := le_max_right b 1
  have hb_eq : bpos = b := max_eq_left hν.1
  have hD4 : 0 ≤ replicaDerivativeBound r 4 := replicaDerivativeBound_nonneg r 4
  have hD6 : 0 ≤ replicaDerivativeBound r 6 := replicaDerivativeBound_nonneg r 6
  let C_q : ℝ := ((bpos ^ 4 + 3) * replicaDerivativeBound r 4 / 48) * Real.exp L_2b
  let C_N : ℝ := replicaDerivativeBound r 6 * (bpos ^ 6 + 15) / 1440 +
    (bpos ^ 4 + 3) * replicaDerivativeBound r 6 / 96
  let C : ℝ := max C_q C_N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hN
  let a : ℝ := (Real.sqrt N)⁻¹
  have ha_sq : a ^ 2 = (N : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have ha4 : a ^ 4 = ((N : ℝ)⁻¹) ^ 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = ((N : ℝ)⁻¹) ^ 2 := by rw [ha_sq]
  have ha6 : a ^ 6 = ((N : ℝ)⁻¹) ^ 3 := by
    calc a ^ 6 = (a ^ 2) ^ 3 := by ring
      _ = ((N : ℝ)⁻¹) ^ 3 := by rw [ha_sq]
  have hcard_a6 : (Fintype.card (Edge N) : ℝ) * a ^ 6 ≤ (2 * (N : ℝ))⁻¹ := by
    have h2card : 2 * (Fintype.card (Edge N) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast two_mul_card_edge_le_sq N
    rw [ha6]
    calc (Fintype.card (Edge N) : ℝ) * ((N : ℝ)⁻¹) ^ 3
        = (2 * (Fintype.card (Edge N) : ℝ)) / (2 * (N : ℝ) ^ 3) := by
          field_simp [hNpos.ne']
      _ ≤ (N : ℝ) ^ 2 / (2 * (N : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right h2card (by positivity)
      _ = (2 * (N : ℝ))⁻¹ := by
          field_simp [hNpos.ne']
  let q0 : ℝ := ∫ J : Coupling N, twoReplicaOverlapSqExpect N J
    ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))
  have hq0_nonneg : 0 ≤ q0 := integral_nonneg fun J ↦ twoReplicaOverlapSqExpect_nonneg N J
  have hd := hasDerivAt_mixtureExpect N r ν A ht
  rw [hd.deriv]
  let μ_prod : Measure (Coupling N) :=
    ((iidDisorder N (mixtureLaw t ht.1.le ht.2.le ν) : ProbabilityMeasure (Coupling N)) :
      Measure (Coupling N))
  let B4_obs : Edge N → (Fin (r + 4) → SpinConfig N) → ℝ := fun e σ ↦
    A (fun ℓ ↦ σ ⟨ℓ.1, Nat.lt_add_right 4 ℓ.2⟩) *
      replicaDerivativePoly r 4 (fun m ↦
        if hm : m < r + 4 then edgeSpinProd e (σ ⟨m, hm⟩) else 0)
  let B_e : Edge N → Coupling N → ℝ := fun e J ↦ replicaExpect N (r + 4) J (B4_obs e)
  have hint_Be : ∀ e : Edge N, Integrable (B_e e) μ_prod := fun e ↦
    Integrable.of_bound (continuous_replicaExpect N (r + 4) (B4_obs e)).aestronglyMeasurable
      (obsSupNorm (B4_obs e)) (ae_of_all _ fun J ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N (r + 4) J (B4_obs e))
  have hmarg_d4 : ∀ e : Edge N,
      (∫ J : Coupling N,
        (∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
          ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) ∂μ_prod) =
      a ^ 4 * ∫ J : Coupling N, B_e e J ∂μ_prod := fun e ↦ by
    dsimp only [μ_prod]
    rw [iidDisorder_def, ProbabilityMeasure.coe_mk]
    exact marginal_fourth_deriv_eq N r e A (mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)
  let err_e : Edge N → ℝ := fun e ↦
    (∫ J : Coupling N,
      ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
        (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) ∂μ_prod) -
    (fourthCumulant ν / 24) * a ^ 4 * (∫ J : Coupling N, B_e e J ∂μ_prod)
  have herr_e_bound : ∀ e : Edge N,
      |err_e e| ≤
        a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * (bpos ^ 6 + 15) / 720 +
        |fourthCumulant ν| / 24 *
          ((1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A) := fun e ↦ by
    dsimp only [err_e]
    rw [mul_assoc (fourthCumulant ν / 24), ← hmarg_d4 e]
    have hint_a : Integrable (fun J : Coupling N ↦
        (∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
          (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) μ_prod := by
      have hc_single := continuous_singleEdgeExpect_pair N r e A
      have hc1 := MeasureTheory.continuous_of_dominated (μ := (ν : Measure ℝ))
        (fun J ↦ (hc_single.comp
          ((continuous_const (y := J)).prodMk continuous_id)).aestronglyMeasurable)
        (fun J ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
        (integrable_const (obsSupNorm A))
        (ae_of_all _ fun x ↦
          hc_single.comp (continuous_id.prodMk (continuous_const (y := x))))
      have hc2 := MeasureTheory.continuous_of_dominated (μ := gaussianReal 0 1)
        (fun J ↦ (hc_single.comp
          ((continuous_const (y := J)).prodMk continuous_id)).aestronglyMeasurable)
        (fun J ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
        (integrable_const (obsSupNorm A))
        (ae_of_all _ fun x ↦
          hc_single.comp (continuous_id.prodMk (continuous_const (y := x))))
      refine Integrable.of_bound (hc1.sub hc2).aestronglyMeasurable
        (obsSupNorm A + obsSupNorm A) (ae_of_all _ fun J ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · calc |∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)|
            ≤ ∫ x : ℝ, |singleEdgeExpect N r J e A x| ∂(ν : Measure ℝ) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ, obsSupNorm A ∂(ν : Measure ℝ) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
          _ = obsSupNorm A := by simp
      · calc |∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1|
            ≤ ∫ x : ℝ, |singleEdgeExpect N r J e A x| ∂gaussianReal 0 1 :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ, obsSupNorm A ∂gaussianReal 0 1 :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
          _ = obsSupNorm A := by simp
    have hc_Be_pair :
        Continuous (fun p : Coupling N × ℝ ↦ B_e e (singleEdgeCoupling p.1 e p.2)) := by
      refine (continuous_replicaExpect N (r + 4) (B4_obs e)).comp (continuous_pi fun e' ↦ ?_)
      by_cases he : e' = e
      · subst he
        simp only [singleEdgeCoupling_def, Function.update_self]
        exact continuous_snd
      · simp only [singleEdgeCoupling_def, Function.update_of_ne he]
        exact (continuous_apply e').comp continuous_fst
    have hint_b : Integrable (fun J : Coupling N ↦
        ∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
          ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) μ_prod := by
      have hrew_b : (fun J : Coupling N ↦
          ∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
            ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) =
          fun J : Coupling N ↦
            a ^ 4 * ∫ x : ℝ, B_e e (singleEdgeCoupling J e x)
              ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) := by
        ext J
        have hpt : ∀ x : ℝ,
            iteratedDeriv 4 (singleEdgeExpect N r J e A) x =
            a ^ 4 * B_e e (singleEdgeCoupling J e x) := fun x ↦
          iteratedDeriv_singleEdgeExpect N r 4 J e A x
        simp_rw [hpt, integral_const_mul]
      rw [hrew_b]
      have hc_int := MeasureTheory.continuous_of_dominated
        (μ := (mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ))
        (fun J ↦ (hc_Be_pair.comp
          ((continuous_const (y := J)).prodMk continuous_id)).aestronglyMeasurable)
        (fun J ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N (r + 4) _ (B4_obs e))
        (integrable_const _)
        (ae_of_all _ fun x ↦
          hc_Be_pair.comp (continuous_id.prodMk (continuous_const (y := x))))
      refine Integrable.of_bound (hc_int.const_mul (a ^ 4)).aestronglyMeasurable
        (a ^ 4 * replicaDerivativeBound r 4 * obsSupNorm A) (ae_of_all _ fun J ↦ ?_)
      rw [Real.norm_eq_abs, ← congr_fun hrew_b J]
      calc |∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
              ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)|
          ≤ ∫ x : ℝ, |iteratedDeriv 4 (singleEdgeExpect N r J e A) x|
              ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, a ^ 4 * replicaDerivativeBound r 4 * obsSupNorm A
              ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ fun x ↦ singleEdge_iteratedDeriv_bound 4 J e A x)
        _ = a ^ 4 * replicaDerivativeBound r 4 * obsSupNorm A := by simp
    have hint_c : Integrable (fun J : Coupling N ↦
        iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) μ_prod := by
      have hrew_c : (fun J : Coupling N ↦ iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) =
          fun J : Coupling N ↦ a ^ 4 * B_e e (singleEdgeCoupling J e 0) :=
        funext fun J ↦ iteratedDeriv_singleEdgeExpect N r 4 J e A 0
      rw [hrew_c]
      have hc_Be0 : Continuous (fun J : Coupling N ↦ B_e e (singleEdgeCoupling J e 0)) := by
        refine (continuous_replicaExpect N (r + 4) (B4_obs e)).comp (continuous_pi fun e' ↦ ?_)
        by_cases he : e' = e
        · subst he; simp only [singleEdgeCoupling_def, Function.update_self]; exact continuous_const
        · simp only [singleEdgeCoupling_def, Function.update_of_ne he]; exact continuous_apply e'
      have hc0 : Continuous (fun J : Coupling N ↦
          a ^ 4 * B_e e (singleEdgeCoupling J e 0)) :=
        continuous_const.mul hc_Be0
      refine Integrable.of_bound hc0.aestronglyMeasurable
        (a ^ 4 * replicaDerivativeBound r 4 * obsSupNorm A) (ae_of_all _ fun J ↦ ?_)
      rw [Real.norm_eq_abs, ← congr_fun hrew_c J]
      exact singleEdge_iteratedDeriv_bound 4 J e A 0
    have hsplit_int :
        (∫ J : Coupling N,
          ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
            (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) ∂μ_prod) -
        (fourthCumulant ν / 24) *
          (∫ J : Coupling N,
            (∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
              ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) ∂μ_prod) =
        (∫ J : Coupling N,
          (((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
            (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) -
            (fourthCumulant ν / 24) *
              iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) ∂μ_prod) -
        (fourthCumulant ν / 24) *
          (∫ J : Coupling N,
            ((∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
              ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) -
              iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) ∂μ_prod) := by
      rw [integral_sub hint_a (hint_c.const_mul _), integral_const_mul,
        integral_sub hint_b hint_c]
      ring
    rw [hsplit_int]
    calc |(∫ J : Coupling N,
            (((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
              (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) -
              (fourthCumulant ν / 24) *
                iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) ∂μ_prod) -
          (fourthCumulant ν / 24) *
            (∫ J : Coupling N,
              ((∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
                ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) -
                iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) ∂μ_prod)|
        ≤ |∫ J : Coupling N,
              (((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
                (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) -
                (fourthCumulant ν / 24) *
                  iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) ∂μ_prod| +
            |fourthCumulant ν / 24| *
              |∫ J : Coupling N,
                ((∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
                  ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) -
                  iteratedDeriv 4 (singleEdgeExpect N r J e A) 0) ∂μ_prod| := by
          rw [← abs_mul]
          exact abs_sub _ _
      _ ≤ (∫ J : Coupling N,
              |((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
                (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) -
                (fourthCumulant ν / 24) *
                  iteratedDeriv 4 (singleEdgeExpect N r J e A) 0| ∂μ_prod) +
            (|fourthCumulant ν| / 24) *
              (∫ J : Coupling N,
                |(∫ x : ℝ, iteratedDeriv 4 (singleEdgeExpect N r J e A) x
                  ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) -
                  iteratedDeriv 4 (singleEdgeExpect N r J e A) 0| ∂μ_prod) := by
          refine add_le_add abs_integral_le_integral_abs ?_
          have hdiv24 : |fourthCumulant ν / 24| = |fourthCumulant ν| / 24 := by
            rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
          rw [hdiv24]
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ ≤ (∫ _ : Coupling N,
              a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * (bpos ^ 6 + 15) / 720
              ∂μ_prod) +
            (|fourthCumulant ν| / 24) *
              (∫ _ : Coupling N,
                (1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A ∂μ_prod) := by
          refine add_le_add
            (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
              (ae_of_all _ fun J ↦ singleEdge_fourth_moment_bound hν J e A))
            (mul_le_mul_of_nonneg_left
              (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun J ↦
                  singleEdge_fourth_deriv_restore hν ht.1.le ht.2.le J e A))
              (by positivity))
      _ = a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * (bpos ^ 6 + 15) / 720 +
            |fourthCumulant ν| / 24 *
              ((1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A) := by
          simp
  have hdecomp :
      (∑ e : Edge N,
        ∫ J : Coupling N,
          ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
            (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) ∂μ_prod) =
      (∑ e : Edge N, err_e e) +
        (fourthCumulant ν / 24) *
          (((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
            mixtureExpect N (r + 4) t ht.1.le ht.2.le ν (B4_obs e)) := by
    have hterm : ∀ e : Edge N,
        (∫ J : Coupling N,
          ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
            (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) ∂μ_prod) =
        err_e e + (fourthCumulant ν / 24) * a ^ 4 * (∫ J : Coupling N, B_e e J ∂μ_prod) :=
      fun e ↦ by dsimp only [err_e]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ha4, mixtureExpect_def]
    ring
  rw [hdecomp]
  have hcancel :
      |((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
        mixtureExpect N (r + 4) t ht.1.le ht.2.le ν (B4_obs e)| ≤
      (replicaDerivativeBound r 4 / 2) * obsSupNorm A *
        mixtureExpect N 2 t ht.1.le ht.2.le ν (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2) := by
    simpa only [mixtureExpect_def, twoReplicaOverlapSqExpect_def, B4_obs] using
      summed_fourth_derivative_bound hN ν t ht.1.le ht.2.le A
  have hqt_le : mixtureExpect N 2 t ht.1.le ht.2.le ν (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2) ≤
      Real.exp L_2b * q0 := by
    have hpos :=
      (hpos_2b (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2) (fun _ ↦ sq_nonneg _) t ht.1.le ht.2.le).2
    have h0_eq : mixtureExpect N 2 0 le_rfl zero_le_one ν
        (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2) = q0 := by
      dsimp only [q0]
      rw [mixtureExpect_zero]
      simp_rw [twoReplicaOverlapSqExpect_def]
    rw [h0_eq] at hpos
    refine hpos.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hq0_nonneg)
    nlinarith [ht.1, ht.2]
  have hk4 : |fourthCumulant ν| ≤ bpos ^ 4 + 3 := by
    rw [hb_eq]; exact hν.abs_fourthCumulant_le
  have hpart1 : |∑ e : Edge N, err_e e| ≤ C_N * obsSupNorm A * (N : ℝ)⁻¹ := by
    calc |∑ e : Edge N, err_e e|
        ≤ ∑ e : Edge N, |err_e e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Edge N,
            (a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * (bpos ^ 6 + 15) / 720 +
              |fourthCumulant ν| / 24 *
                ((1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A)) :=
          Finset.sum_le_sum fun e _ ↦ herr_e_bound e
      _ ≤ ∑ _ : Edge N,
            (a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A * (bpos ^ 6 + 15) / 720 +
              (bpos ^ 4 + 3) / 24 *
                ((1 / 2 : ℝ) * a ^ 6 * replicaDerivativeBound r 6 * obsSupNorm A)) := by
          refine Finset.sum_le_sum fun _ _ ↦ ?_
          have hobs : 0 ≤ obsSupNorm A := obsSupNorm_nonneg A
          gcongr
      _ = ((Fintype.card (Edge N) : ℝ) * a ^ 6) *
            (2 * (replicaDerivativeBound r 6 * (bpos ^ 6 + 15) / 1440 +
              (bpos ^ 4 + 3) * replicaDerivativeBound r 6 / 96) * obsSupNorm A) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ (2 * (N : ℝ))⁻¹ * (2 * C_N * obsSupNorm A) := by
          have hobs : 0 ≤ obsSupNorm A := obsSupNorm_nonneg A
          refine mul_le_mul_of_nonneg_right hcard_a6 ?_
          change 0 ≤ 2 * (replicaDerivativeBound r 6 * (bpos ^ 6 + 15) / 1440 +
            (bpos ^ 4 + 3) * replicaDerivativeBound r 6 / 96) * obsSupNorm A
          positivity
      _ = C_N * obsSupNorm A * (N : ℝ)⁻¹ := by
          field_simp [hNpos.ne']
  have hpart2 :
      |(fourthCumulant ν / 24) *
        (((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
          mixtureExpect N (r + 4) t ht.1.le ht.2.le ν (B4_obs e))| ≤
      C_q * obsSupNorm A * q0 := by
    rw [abs_mul]
    have hdiv24 : |fourthCumulant ν / 24| = |fourthCumulant ν| / 24 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
    rw [hdiv24]
    calc (|fourthCumulant ν| / 24) *
            |((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
              mixtureExpect N (r + 4) t ht.1.le ht.2.le ν (B4_obs e)|
        ≤ ((bpos ^ 4 + 3) / 24) *
            ((replicaDerivativeBound r 4 / 2) * obsSupNorm A *
              mixtureExpect N 2 t ht.1.le ht.2.le ν
                (fun σ ↦ pSpinOverlap (σ 0) (σ 1) ^ 2)) := by
          exact mul_le_mul (div_le_div_of_nonneg_right hk4 (by norm_num)) hcancel
            (abs_nonneg _) (by positivity)
      _ ≤ ((bpos ^ 4 + 3) / 24) *
            ((replicaDerivativeBound r 4 / 2) * obsSupNorm A * (Real.exp L_2b * q0)) := by
          have hobs : 0 ≤ obsSupNorm A := obsSupNorm_nonneg A
          gcongr
      _ = C_q * obsSupNorm A * q0 := by
          dsimp only [C_q]
          ring
  calc |∑ e : Edge N, err_e e +
          fourthCumulant ν / 24 *
            (((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
              mixtureExpect N (r + 4) t ht.1.le ht.2.le ν (B4_obs e))|
      ≤ |∑ e : Edge N, err_e e| +
          |fourthCumulant ν / 24 *
            (((N : ℝ)⁻¹) ^ 2 * ∑ e : Edge N,
              mixtureExpect N (r + 4) t ht.1.le ht.2.le ν (B4_obs e))| := abs_add_le _ _
    _ ≤ C_N * obsSupNorm A * (N : ℝ)⁻¹ + C_q * obsSupNorm A * q0 :=
        add_le_add hpart1 hpart2
    _ ≤ C * obsSupNorm A * (N : ℝ)⁻¹ + C * obsSupNorm A * q0 := by
        have hobs : 0 ≤ obsSupNorm A := obsSupNorm_nonneg A
        have hCN_le : C_N ≤ C := le_max_right _ _
        have hCq_le : C_q ≤ C := le_max_left _ _
        gcongr
    _ = C * obsSupNorm A * (q0 + (N : ℝ)⁻¹) := by
        ring

/-- Theorem 1: Finite-volume disorder comparison for the zero-field
SK model at $\beta = 1$. For every $r \ge 1$ and $b \ge 1$, there exist finite constants
$C_{r,b} \ge 0$ and $L_{r,b} \ge 0$ such that for every bounded symmetric variance-one law $\nu$
supported on $[-b, b]$, every $N \ge 2$, and every deterministic observable
$A : \Sigma_N^r \to \mathbb{R}$,
1.
   $|\mathbb{E}_\nu\langle A\rangle - \mathbb{E}_G\langle A\rangle| \le
   C_{r,b} \|A\|_\infty (\mathbb{E}_G\langle R_{12}^2\rangle + N^{-1})$,
2. if $A \ge 0$, then
   $e^{-L_{r,b}} \mathbb{E}_G\langle A\rangle \le \mathbb{E}_\nu\langle A\rangle \le
   e^{L_{r,b}} \mathbb{E}_G\langle A\rangle$. -/
theorem finite_volume_comparison (r : ℕ) (b : ℝ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ {N : ℕ}, 2 ≤ N →
        ∀ {ν : ProbabilityMeasure ℝ}, IsBoundedSymmetricUnitVar b ν →
        ∀ (A : (Fin r → SpinConfig N) → ℝ),
          |(∫ J : Coupling N, replicaExpect N r J A
              ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) -
            (∫ J : Coupling N, replicaExpect N r J A
              ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)))| ≤
            C * obsSupNorm A *
              ((∫ J : Coupling N, twoReplicaOverlapSqExpect N J
                  ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) :
                    Measure (Coupling N))) + (N : ℝ)⁻¹)) ∧
      (∀ {N : ℕ}, 2 ≤ N →
        ∀ {ν : ProbabilityMeasure ℝ}, IsBoundedSymmetricUnitVar b ν →
        ∀ {A : (Fin r → SpinConfig N) → ℝ}, (∀ σ, 0 ≤ A σ) →
          Real.exp (-L) * (∫ J : Coupling N, replicaExpect N r J A
              ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) :
                Measure (Coupling N))) ≤
            (∫ J : Coupling N, replicaExpect N r J A
              ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ∧
          (∫ J : Coupling N, replicaExpect N r J A
              ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) ≤
            Real.exp L * (∫ J : Coupling N, replicaExpect N r J A
              ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) :
                Measure (Coupling N)))) := by
  obtain ⟨L_rb, hL_rb_nonneg, hpos_rb⟩ := positive_comparison_mixture r b
  obtain ⟨L_2b, hL_2b_nonneg, hpos_2b⟩ := positive_comparison_mixture 2 b
  let bpos : ℝ := max b 1
  have hbpos : 1 ≤ bpos := le_max_right b 1
  have hD4 : 0 ≤ replicaDerivativeBound r 4 := replicaDerivativeBound_nonneg r 4
  have hD6 : 0 ≤ replicaDerivativeBound r 6 := replicaDerivativeBound_nonneg r 6
  let C_q : ℝ := ((bpos ^ 4 + 3) * replicaDerivativeBound r 4 / 48) * Real.exp L_2b
  let C_N : ℝ := replicaDerivativeBound r 6 * (bpos ^ 6 + 15) / 1440 +
    (bpos ^ 4 + 3) * replicaDerivativeBound r 6 / 96
  let C : ℝ := max C_q C_N
  have hC_nonneg : 0 ≤ C := le_max_of_le_left (by positivity)
  refine ⟨C, L_rb, hC_nonneg, hL_rb_nonneg, ?_, ?_⟩
  · intro N hN ν hν A
    let F : ℝ → ℝ := fun t ↦
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then mixtureExpect N r t ht.1 ht.2 ν A else 0
    let K : ℝ := C * obsSupNorm A *
      ((∫ J : Coupling N, twoReplicaOverlapSqExpect N J
          ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N))) +
        (N : ℝ)⁻¹)
    have hF_deriv_bound : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), |deriv F t| ≤ K := fun t ht ↦ by
      rw [interior_Icc] at ht
      exact mixtureExpect_deriv_bound hN hL_2b_nonneg hν (fun A ↦ hpos_2b hN hν (A := A)) A ht
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_mixtureExpect N r ν A
    have hF_diff : DifferentiableOn ℝ F (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hasDerivAt_mixtureExpect N r ν A ht).differentiableAt.differentiableWithinAt
    have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hupper : F 1 - F 0 ≤ K := by
      let φ : ℝ → ℝ := fun t ↦ F t - K * t
      have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
        hF_cont.sub (continuous_const.mul continuous_id).continuousOn
      have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) 1)) :=
        hF_diff.sub (differentiable_id.const_mul K).differentiableOn
      have hφ_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv φ t ≤ 0 := fun t ht ↦ by
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rw [interior_Icc] at ht; exact ht
        have hd_mix := hasDerivAt_mixtureExpect N r ν A ht'
        have hdF : HasDerivAt F (deriv F t) t := by
          rw [hd_mix.deriv]
          exact hd_mix
        have hdφ : HasDerivAt φ (deriv F t - K * 1) t :=
          hdF.sub ((hasDerivAt_id t).const_mul K)
        rw [hdφ.deriv]
        linarith [(abs_le.mp (hF_deriv_bound t ht)).2]
      have hle := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hφ_cont hφ_diff hφ_nonpos
        h0_icc h1_icc zero_le_one
      dsimp only [φ] at hle
      linarith
    have hlower : -K ≤ F 1 - F 0 := by
      let ψ : ℝ → ℝ := fun t ↦ F t + K * t
      have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
        hF_cont.add (continuous_const.mul continuous_id).continuousOn
      have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Icc (0 : ℝ) 1)) :=
        hF_diff.add (differentiable_id.const_mul K).differentiableOn
      have hψ_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv ψ t := fun t ht ↦ by
        have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rw [interior_Icc] at ht; exact ht
        have hd_mix := hasDerivAt_mixtureExpect N r ν A ht'
        have hdF : HasDerivAt F (deriv F t) t := by
          rw [hd_mix.deriv]
          exact hd_mix
        have hdψ : HasDerivAt ψ (deriv F t + K * 1) t :=
          hdF.add ((hasDerivAt_id t).const_mul K)
        rw [hdψ.deriv]
        linarith [(abs_le.mp (hF_deriv_bound t ht)).1]
      have hle := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hψ_cont hψ_diff hψ_nonneg
        h0_icc h1_icc zero_le_one
      dsimp only [ψ] at hle
      linarith
    have hF0 : F 0 = ∫ J : Coupling N, replicaExpect N r J A
        ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
      dsimp only [F]
      rw [dite_eq_left h0_icc, mixtureExpect_zero]
    have hF1 : F 1 = ∫ J : Coupling N, replicaExpect N r J A
        ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
      dsimp only [F]
      rw [dite_eq_left h1_icc, mixtureExpect_one]
    rw [← hF1, ← hF0]
    exact abs_le.mpr ⟨hlower, hupper⟩
  · intro N hN ν hν A hA
    simpa [mixtureExpect_zero, mixtureExpect_one] using
      hpos_rb hN hν hA 1 zero_le_one le_rfl

end Papers.arxiv_2609_14273

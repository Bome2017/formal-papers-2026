module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_26739.MarginalAlgorithms

/-!
# Convergence of Algorithms 3 and 4 for Relaxed-Marginal Optimal Transport (`arXiv:2606.26739`)

This module proves convergence of **Algorithm 3** (`alg3Seq`, Eq. `(31)`) and **Algorithm 4**
(`alg4PlanSeq`, Eqs. `(32)`--`(37)`) in Abigail Langbridge, Martin Corless, and Robert Shorten,
*"Sinkhorn-Knopp balancing with generalised martingale-type constraints"* (`arXiv:2606.26739v1`,
Section 5.1--5.2) to the unique optimal transport plan `T^*` of `\eqref{eq:GenOpt}`:

- `alg3Seq_embed_eq_cyclicKLSeq`: embedding `(T(k), u(k), v(k))` into
  `W = Z ⊕ (ι \ I) ⊕ (κ \ J) → ℝ` equates iteration `k` of Algorithm 3 with iteration
  `k * (|ι| + |κ|)` of cyclic KL projection (`cyclicKLSeq`) cycling through all `|ι|` row
  constraints and all `|κ|` column constraints.
- `tendsto_alg3Seq_and_isMinOn`: under the interior-feasibility and positive-data hypotheses of
  Lemma 2b and Theorem 1, `alg3Seq` converges entrywise to the unique minimizer `T^*` of
  `\eqref{eq:GenOpt}` on `RelaxedMarginalsFeasibleSet`, while `(u(k), v(k))` converge to the
  relaxed row and column marginals of `T^*`.
- `tendsto_alg4PlanSeq_and_isMinOn`: via `alg4PlanSeq_eq_alg3Seq`, the dual-scaling plans
  `T(k)_{ij} = d_{1i}(k) K_{ij} d_{2j}(k)` produced by Algorithm 4 converge to the same
  unique minimizer `T^*`.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set

namespace Papers.arxiv_2606_26739

/-- Canonical enumeration of row and column constraints `ι ⊕ κ ≃ Fin (|ι| + |κ|)` placing all
row constraints `0 .. |ι|-1` before all column constraints `|ι| .. |ι|+|κ|-1`. -/
noncomputable def margConstraintEquiv (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ι ⊕ κ ≃ Fin (Fintype.card ι + Fintype.card κ) :=
  ((Fintype.equivFin ι).sumCongr (Fintype.equivFin κ)).trans finSumFinEquiv

section MarginalConvergence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma margConstraintEquiv_symm_inl (r : ℕ)
    (hr : r < Fintype.card ι) :
    (margConstraintEquiv ι κ).symm ⟨r, by omega⟩ =
      Sum.inl ((Fintype.equivFin ι).symm ⟨r, hr⟩) := by
  apply (margConstraintEquiv ι κ).injective
  simp [margConstraintEquiv]

omit [DecidableEq ι] [DecidableEq κ] in
private lemma margConstraintEquiv_symm_inr (s : ℕ)
    (hs : s < Fintype.card κ) :
    (margConstraintEquiv ι κ).symm ⟨Fintype.card ι + s, by omega⟩ =
      Sum.inr ((Fintype.equivFin κ).symm ⟨s, hs⟩) := by
  apply (margConstraintEquiv ι κ).injective
  simp [margConstraintEquiv, finSumFinEquiv_apply_right]

private lemma hasInteriorKLProjections_marg
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {utilde : ι → ℝ} {vtilde : κ → ℝ}
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    (hint : ∀ p ∈ Z, ∃ T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J, 0 < T p.1 p.2)
    [Nonempty ι] :
    let e := margConstraintEquiv ι κ
    HasInteriorKLProjections
      (margGamma Z I J γ₁ γ₂)
      (fun l ↦ margA Z I J (e.symm l))
      (fun l ↦ margB utilde vtilde I J (e.symm l)) := by
  intro e
  have hγ_pos : ∀ w : {p // p ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J},
      0 < margGamma Z I J γ₁ γ₂ w := by
    rintro (p | i | j)
    · exact zero_lt_one
    · exact hγ₁_pos i.1 i.2
    · exact hγ₂_pos j.1 j.2
  refine hasInteriorKLProjections_of_exists_pos hγ_pos fun w ↦ ?_
  by_cases hZ : Z.Nonempty
  · choose T_p hTp_mem hTp_pos using hint
    let c : ℝ := (Z.card : ℝ)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hZ))
    let T_all : Matrix ι κ ℝ := Matrix.of fun i j ↦ ∑ p ∈ Z.attach, c * T_p p.1 p.2 i j
    have hT_all_allow : T_all ∈ AllowablePlans Z := by
      refine ⟨fun i j ↦ Finset.sum_nonneg fun p _ ↦
        mul_nonneg hc_pos.le ((hTp_mem p.1 p.2).1.1 i j), fun i j hij ↦ ?_⟩
      dsimp [T_all, Matrix.of_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [(hTp_mem p.1 p.2).1.2 i j hij, mul_zero]
    have hT_all_pos : ∀ p ∈ Z, 0 < T_all p.1 p.2 := by
      intro p hp
      have hterm : c * T_p p hp p.1 p.2 ≤ T_all p.1 p.2 := by
        dsimp [T_all, Matrix.of_apply]
        exact Finset.single_le_sum
          (fun q _ ↦ mul_nonneg hc_pos.le ((hTp_mem q.1 q.2).1.1 p.1 p.2))
          (Finset.mem_attach Z ⟨p, hp⟩)
      exact lt_of_lt_of_le (mul_pos hc_pos (hTp_pos p hp)) hterm
    have hsum_c : (Z.card : ℝ) * c = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (Finset.card_pos.mpr hZ).ne')
    have hT_all_rel : SatisfiesRelaxedMarginals utilde vtilde I J T_all := by
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · dsimp [T_all, Matrix.of_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have hrow : ∀ p ∈ Z.attach, ∑ j : κ, T_p p.1 p.2 i j = utilde i :=
          fun p _ ↦ (hTp_mem p.1 p.2).2.1 i hi
        rw [Finset.sum_congr rfl fun p hp ↦ by rw [hrow p hp], Finset.sum_const,
          Finset.card_attach, nsmul_eq_mul, ← mul_assoc, mul_comm c, hsum_c, one_mul]
      · dsimp [T_all, Matrix.of_apply]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have hcol : ∀ p ∈ Z.attach, ∑ i : ι, T_p p.1 p.2 i j = vtilde j :=
          fun p _ ↦ (hTp_mem p.1 p.2).2.2 j hj
        rw [Finset.sum_congr rfl fun p hp ↦ by rw [hcol p hp], Finset.sum_const,
          Finset.card_attach, nsmul_eq_mul, ← mul_assoc, mul_comm c, hsum_c, one_mul]
    let u_all : {i : ι // i ∉ I} → ℝ := fun i ↦ ∑ j : κ, T_all i.1 j
    let v_all : {j : κ // j ∉ J} → ℝ := fun j ↦ ∑ i : ι, T_all i j.1
    have hu_all_pos : ∀ i : {i : ι // i ∉ I}, 0 < u_all i := by
      intro i
      obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i.1
      exact Finset.sum_pos' (fun j _ ↦ hT_all_allow.1 i.1 j)
        ⟨j₀, Finset.mem_univ _, hT_all_pos (i.1, j₀) hj₀⟩
    have hv_all_pos : ∀ j : {j : κ // j ∉ J}, 0 < v_all j := by
      intro j
      obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j.1
      exact Finset.sum_pos' (fun i _ ↦ hT_all_allow.1 i j.1)
        ⟨i₀, Finset.mem_univ _, hT_all_pos (i₀, j.1) hi₀⟩
    refine ⟨margEmbed Z I J T_all u_all v_all, ?_, ?_⟩
    · rintro (p | i | j)
      · exact hT_all_pos p.1 p.2
      · exact hu_all_pos i
      · exact hv_all_pos j
    · rcases hsym : e.symm w with i | j
      · rw [marg_sum_formula]
        dsimp only [margB]
        by_cases hi : i ∈ I
        · simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero]
          rw [← row_sum_eq_filter_Z hT_all_allow.2]
          exact hT_all_rel.1 i hi
        · simp only [dite_eq_left hi, ite_eq_right hi]
          rw [← row_sum_eq_filter_Z hT_all_allow.2, sub_self]
      · rw [marg_sum_formula]
        dsimp only [margB]
        by_cases hj : j ∈ J
        · simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero]
          rw [← col_sum_eq_filter_Z hT_all_allow.2]
          exact hT_all_rel.2 j hj
        · simp only [dite_eq_left hj, ite_eq_right hj]
          rw [← col_sum_eq_filter_Z hT_all_allow.2, sub_self]
  · rw [Finset.not_nonempty_iff_eq_empty] at hZ
    subst hZ
    obtain ⟨j₀, hj₀⟩ := hZ_ne.1 (Classical.arbitrary ι)
    simp at hj₀

private lemma klProjection_row_step
    {Z : Finset (ι × κ)} {utilde : ι → ℝ} {vtilde : κ → ℝ}
    (hutilde_pos : ∀ i : ι, 0 < utilde i)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    (hAss : HasInteriorKLProjections
      (margGamma Z I J γ₁ γ₂)
      (fun l ↦ margA Z I J ((margConstraintEquiv ι κ).symm l))
      (fun l ↦ margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l)))
    {l : Fin (Fintype.card ι + Fintype.card κ)} {i₀ : ι}
    (hl : (margConstraintEquiv ι κ).symm l = Sum.inl i₀)
    {T : Matrix ι κ ℝ} (hT_pos : T ∈ PosSupportPlans Z)
    {u : ι → ℝ} (hu_pos : ∀ i ∉ I, 0 < u i)
    {v : κ → ℝ} (hv_pos : ∀ j ∉ J, 0 < v j) :
    let c := alg3RowMult utilde I γ₁ T u i₀
    let T' : Matrix ι κ ℝ := Matrix.of fun i j ↦
      if (i, j) ∈ Z then (if i = i₀ then c else 1) * T i j else 0
    let u' : ι → ℝ := fun i ↦
      if i = i₀ then (if i ∈ I then u i else c ^ (-1 / γ₁ i) * u i) else u i
    0 < c ∧ T' ∈ PosSupportPlans Z ∧ (∀ i ∉ I, 0 < u' i) ∧
      klProjection hAss l (margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1)) =
        margEmbed Z I J T' (fun i ↦ u' i.1) (fun j ↦ v j.1) := by
  intro c T' u'
  have hrow_pos : 0 < ∑ j : κ, T i₀ j := by
    obtain ⟨j₀, hj₀⟩ := hZ_ne.1 i₀
    exact Finset.sum_pos'
      (fun j _ ↦ (posSupportPlans_subset_allowablePlans Z hT_pos).1 i₀ j)
      ⟨j₀, Finset.mem_univ _, hT_pos.1 (i₀, j₀) hj₀⟩
  have hc_pos : 0 < c := by
    dsimp only [c, alg3RowMult]
    split_ifs with hi₀
    · exact div_pos (hutilde_pos i₀) hrow_pos
    · exact Real.rpow_pos_of_pos (div_pos (hu_pos i₀ hi₀) hrow_pos) _
  have hT'_pos : T' ∈ PosSupportPlans Z := by
    refine ⟨fun p hp ↦ ?_, fun i j hij ↦ by simp [T', hij]⟩
    dsimp only [T', Matrix.of_apply]
    simp only [ite_eq_left hp]
    split_ifs
    · exact mul_pos hc_pos (hT_pos.1 p hp)
    · simpa using hT_pos.1 p hp
  have hu'_pos : ∀ i ∉ I, 0 < u' i := by
    intro i hi
    dsimp only [u']
    by_cases heq : i = i₀
    · simp only [heq, ↓reduceIte, ite_eq_right (heq ▸ hi)]
      exact mul_pos (Real.rpow_pos_of_pos hc_pos _) (hu_pos i₀ (heq ▸ hi))
    · simp only [heq, ↓reduceIte]
      exact hu_pos i hi
  have hγ_vec_pos : ∀ w, 0 < margGamma Z I J γ₁ γ₂ w := by
    rintro (p | i | j)
    · exact zero_lt_one
    · exact hγ₁_pos i.1 i.2
    · exact hγ₂_pos j.1 j.2
  have hx_pos : margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1) ∈ PosOrthant _ := by
    rintro (p | i | j)
    · exact hT_pos.1 p.1 p.2
    · exact hu_pos i.1 i.2
    · exact hv_pos j.1 j.2
  have hw_pos : margEmbed Z I J T' (fun i ↦ u' i.1) (fun j ↦ v j.1) ∈ PosOrthant _ := by
    rintro (p | i | j)
    · exact hT'_pos.1 p.1 p.2
    · exact hu'_pos i.1 i.2
    · exact hv_pos j.1 j.2
  have hw_eq : ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w *
      margEmbed Z I J T' (fun i ↦ u' i.1) (fun j ↦ v j.1) w =
      margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l) := by
    rw [hl, marg_sum_formula]
    dsimp only [margB]
    have hrow_T' : (∑ p ∈ Z with p.1 = i₀, T' p.1 p.2) = c * ∑ j : κ, T i₀ j := by
      rw [← row_sum_eq_filter_Z hT'_pos.2 i₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [T', Matrix.of_apply]
      by_cases hij : (i₀, j) ∈ Z
      · simp [hij]
      · have h0 := hT_pos.2 i₀ j hij
        simp [hij, h0]
    by_cases hi₀ : i₀ ∈ I
    · simp only [dite_eq_right (not_not.mpr hi₀), ite_eq_left hi₀, sub_zero, hrow_T']
      dsimp only [c, alg3RowMult]
      simp only [ite_eq_left hi₀]
      exact div_mul_cancel₀ _ hrow_pos.ne'
    · simp only [dite_eq_left hi₀, ite_eq_right hi₀, hrow_T', u', ↓reduceIte]
      have hc_def : c = (u i₀ / ∑ j : κ, T i₀ j) ^ (γ₁ i₀ / (1 + γ₁ i₀)) := by
        dsimp only [c, alg3RowMult]
        simp only [ite_eq_right hi₀]
      have heq := eq_of_rpow_eq_div_rpow hc_pos (hu_pos i₀ hi₀) hrow_pos
        (hγ₁_pos i₀ hi₀) hc_def
      linarith
  have hscaling : ∀ w,
      margEmbed Z I J T' (fun i ↦ u' i.1) (fun j ↦ v j.1) w =
        c ^ (margA Z I J ((margConstraintEquiv ι κ).symm l) w / margGamma Z I J γ₁ γ₂ w) *
          margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1) w := by
    rintro (p | i | j)
    · dsimp only [margGamma, margEmbed, Sum.elim_inl]
      rw [hl]
      simp only [margA, Sum.elim_inl, div_one, T', Matrix.of_apply, ite_eq_left p.2]
      split_ifs <;> simp
    · dsimp only [margGamma, margEmbed, Sum.elim_inr, Sum.elim_inl]
      rw [hl]
      simp only [margA, Sum.elim_inr, Sum.elim_inl, u']
      by_cases heq : i.1 = i₀
      · have hi₀ : i₀ ∉ I := heq ▸ i.2
        simp only [heq, ↓reduceIte, ite_eq_right hi₀, neg_div]
      · simp [heq]
    · dsimp only [margGamma, margEmbed, Sum.elim_inr]
      rw [hl]
      simp [margA]
  have hw_min : IsMinOn
      (fun x ↦ weightedKL (margGamma Z I J γ₁ γ₂) x
        (margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1)))
      (NonnegOrthant _ ∩
        {x | ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w * x w =
          margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l)})
      (margEmbed Z I J T' (fun i ↦ u' i.1) (fun j ↦ v j.1)) := by
    refine ((isMinOn_singleConstraint_weightedKL_iff hx_pos hγ_vec_pos _ _
      ⟨_, hw_pos, hw_eq⟩ (posOrthant_subset_nonnegOrthant _ hw_pos)).mpr
      ⟨c, hc_pos, hscaling, ?_⟩).1
    calc ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w *
            margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1) w *
            c ^ (margA Z I J ((margConstraintEquiv ι κ).symm l) w / margGamma Z I J γ₁ γ₂ w)
        = ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w *
            margEmbed Z I J T' (fun i ↦ u' i.1) (fun j ↦ v j.1) w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hscaling w]; ring
      _ = margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l) := hw_eq
  refine ⟨hc_pos, hT'_pos, hu'_pos, ?_⟩
  exact (klProjection_unique hγ_vec_pos hAss l hx_pos
    (posOrthant_subset_nonnegOrthant _ hw_pos) hw_eq hw_min).symm

private lemma klProjection_col_step
    {Z : Finset (ι × κ)} {utilde : ι → ℝ} {vtilde : κ → ℝ}
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    (hAss : HasInteriorKLProjections
      (margGamma Z I J γ₁ γ₂)
      (fun l ↦ margA Z I J ((margConstraintEquiv ι κ).symm l))
      (fun l ↦ margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l)))
    {l : Fin (Fintype.card ι + Fintype.card κ)} {j₀ : κ}
    (hl : (margConstraintEquiv ι κ).symm l = Sum.inr j₀)
    {T : Matrix ι κ ℝ} (hT_pos : T ∈ PosSupportPlans Z)
    {u : ι → ℝ} (hu_pos : ∀ i ∉ I, 0 < u i)
    {v : κ → ℝ} (hv_pos : ∀ j ∉ J, 0 < v j) :
    let c := if j₀ ∈ J then vtilde j₀ / ∑ i : ι, T i j₀
      else (v j₀ / ∑ i : ι, T i j₀) ^ (γ₂ j₀ / (1 + γ₂ j₀))
    let T' : Matrix ι κ ℝ := Matrix.of fun i j ↦
      if (i, j) ∈ Z then T i j * (if j = j₀ then c else 1) else 0
    let v' : κ → ℝ := fun j ↦
      if j = j₀ then (if j ∈ J then v j else c ^ (-1 / γ₂ j) * v j) else v j
    0 < c ∧ T' ∈ PosSupportPlans Z ∧ (∀ j ∉ J, 0 < v' j) ∧
      klProjection hAss l (margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1)) =
        margEmbed Z I J T' (fun i ↦ u i.1) (fun j ↦ v' j.1) := by
  intro c T' v'
  have hcol_pos : 0 < ∑ i : ι, T i j₀ := by
    obtain ⟨i₀, hi₀⟩ := hZ_ne.2 j₀
    exact Finset.sum_pos'
      (fun i _ ↦ (posSupportPlans_subset_allowablePlans Z hT_pos).1 i j₀)
      ⟨i₀, Finset.mem_univ _, hT_pos.1 (i₀, j₀) hi₀⟩
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with hj₀
    · exact div_pos (hvtilde_pos j₀) hcol_pos
    · exact Real.rpow_pos_of_pos (div_pos (hv_pos j₀ hj₀) hcol_pos) _
  have hT'_pos : T' ∈ PosSupportPlans Z := by
    refine ⟨fun p hp ↦ ?_, fun i j hij ↦ by simp [T', hij]⟩
    dsimp only [T', Matrix.of_apply]
    simp only [ite_eq_left hp]
    split_ifs
    · exact mul_pos (hT_pos.1 p hp) hc_pos
    · simpa using hT_pos.1 p hp
  have hv'_pos : ∀ j ∉ J, 0 < v' j := by
    intro j hj
    dsimp only [v']
    by_cases heq : j = j₀
    · simp only [heq, ↓reduceIte, ite_eq_right (heq ▸ hj)]
      exact mul_pos (Real.rpow_pos_of_pos hc_pos _) (hv_pos j₀ (heq ▸ hj))
    · simp only [heq, ↓reduceIte]
      exact hv_pos j hj
  have hγ_vec_pos : ∀ w, 0 < margGamma Z I J γ₁ γ₂ w := by
    rintro (p | i | j)
    · exact zero_lt_one
    · exact hγ₁_pos i.1 i.2
    · exact hγ₂_pos j.1 j.2
  have hx_pos : margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1) ∈ PosOrthant _ := by
    rintro (p | i | j)
    · exact hT_pos.1 p.1 p.2
    · exact hu_pos i.1 i.2
    · exact hv_pos j.1 j.2
  have hw_pos : margEmbed Z I J T' (fun i ↦ u i.1) (fun j ↦ v' j.1) ∈ PosOrthant _ := by
    rintro (p | i | j)
    · exact hT'_pos.1 p.1 p.2
    · exact hu_pos i.1 i.2
    · exact hv'_pos j.1 j.2
  have hw_eq : ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w *
      margEmbed Z I J T' (fun i ↦ u i.1) (fun j ↦ v' j.1) w =
      margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l) := by
    rw [hl, marg_sum_formula]
    dsimp only [margB]
    have hcol_T' : (∑ p ∈ Z with p.2 = j₀, T' p.1 p.2) = (∑ i : ι, T i j₀) * c := by
      rw [← col_sum_eq_filter_Z hT'_pos.2 j₀, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [T', Matrix.of_apply]
      by_cases hij : (i, j₀) ∈ Z
      · simp [hij]
      · have h0 := hT_pos.2 i j₀ hij
        simp [hij, h0]
    by_cases hj₀ : j₀ ∈ J
    · simp only [dite_eq_right (not_not.mpr hj₀), ite_eq_left hj₀, sub_zero, hcol_T']
      dsimp only [c]
      simp only [ite_eq_left hj₀]
      rw [mul_comm]
      exact div_mul_cancel₀ _ hcol_pos.ne'
    · simp only [dite_eq_left hj₀, ite_eq_right hj₀, hcol_T', v', ↓reduceIte]
      have hc_def : c = (v j₀ / ∑ i : ι, T i j₀) ^ (γ₂ j₀ / (1 + γ₂ j₀)) := by
        dsimp only [c]
        simp only [ite_eq_right hj₀]
      have heq := eq_of_rpow_eq_div_rpow hc_pos (hv_pos j₀ hj₀) hcol_pos
        (hγ₂_pos j₀ hj₀) hc_def
      linarith
  have hscaling : ∀ w,
      margEmbed Z I J T' (fun i ↦ u i.1) (fun j ↦ v' j.1) w =
        c ^ (margA Z I J ((margConstraintEquiv ι κ).symm l) w / margGamma Z I J γ₁ γ₂ w) *
          margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1) w := by
    rintro (p | i | j)
    · dsimp only [margGamma, margEmbed, Sum.elim_inl]
      rw [hl]
      simp only [margA, Sum.elim_inl, div_one, T', Matrix.of_apply, ite_eq_left p.2]
      split_ifs <;> simp [mul_comm]
    · dsimp only [margGamma, margEmbed, Sum.elim_inr, Sum.elim_inl]
      rw [hl]
      simp [margA]
    · dsimp only [margGamma, margEmbed, Sum.elim_inr]
      rw [hl]
      simp only [margA, Sum.elim_inr, v']
      by_cases heq : j.1 = j₀
      · have hj₀ : j₀ ∉ J := heq ▸ j.2
        simp only [heq, ↓reduceIte, ite_eq_right hj₀, neg_div]
      · simp [heq]
  have hw_min : IsMinOn
      (fun x ↦ weightedKL (margGamma Z I J γ₁ γ₂) x
        (margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1)))
      (NonnegOrthant _ ∩
        {x | ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w * x w =
          margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l)})
      (margEmbed Z I J T' (fun i ↦ u i.1) (fun j ↦ v' j.1)) := by
    refine ((isMinOn_singleConstraint_weightedKL_iff hx_pos hγ_vec_pos _ _
      ⟨_, hw_pos, hw_eq⟩ (posOrthant_subset_nonnegOrthant _ hw_pos)).mpr
      ⟨c, hc_pos, hscaling, ?_⟩).1
    calc ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w *
            margEmbed Z I J T (fun i ↦ u i.1) (fun j ↦ v j.1) w *
            c ^ (margA Z I J ((margConstraintEquiv ι κ).symm l) w / margGamma Z I J γ₁ γ₂ w)
        = ∑ w, margA Z I J ((margConstraintEquiv ι κ).symm l) w *
            margEmbed Z I J T' (fun i ↦ u i.1) (fun j ↦ v' j.1) w := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hscaling w]; ring
      _ = margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l) := hw_eq
  refine ⟨hc_pos, hT'_pos, hv'_pos, ?_⟩
  exact (klProjection_unique hγ_vec_pos hAss l hx_pos
    (posOrthant_subset_nonnegOrthant _ hw_pos) hw_eq hw_min).symm

/-- **Cycle correspondence between Algorithm 3 and cyclic KL projection**
(`arXiv:2606.26739`, Section 5.1--5.2): in `W = Z ⊕ (ι \ I) ⊕ (κ \ J) → ℝ`, the `k`-th outer
iteration `(T(k), u(k), v(k))` of Algorithm 3 (`alg3Seq`) equals iterate `k * (|ι| + |κ|)` of
`cyclicKLSeq`. -/
theorem alg3Seq_embed_eq_cyclicKLSeq
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    [Nonempty ι] [Nonempty κ]
    (hAss : HasInteriorKLProjections
      (margGamma Z I J γ₁ γ₂)
      (fun l ↦ margA Z I J ((margConstraintEquiv ι κ).symm l))
      (fun l ↦ margB utilde vtilde I J ((margConstraintEquiv ι κ).symm l))) :
    ∀ k : ℕ,
      (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 ∈ PosSupportPlans Z ∧
      (∀ i ∉ I, 0 < (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i) ∧
      (∀ j ∉ J, 0 < (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2 j) ∧
      margEmbed Z I J
        (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
        (fun i ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i.1)
        (fun j ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2 j.1) =
      cyclicKLSeq hAss
        (margEmbed Z I J K (fun i ↦ utilde i.1) (fun j ↦ vtilde j.1))
        (k * (Fintype.card ι + Fintype.card κ)) := by
  let N := Fintype.card ι + Fintype.card κ
  have hN_pos : 0 < N := by
    have := Fintype.card_pos (α := ι)
    omega
  have : NeZero N := ⟨hN_pos.ne'⟩
  let eι := Fintype.equivFin ι
  let eκ := Fintype.equivFin κ
  let xtilde := margEmbed Z I J K (fun i ↦ utilde i.1) (fun j ↦ vtilde j.1)
  intro k
  induction k with
  | zero =>
    refine ⟨⟨fun p hp ↦ by simpa [alg3Seq, hp] using hK p hp,
      fun i j hij ↦ by simp [alg3Seq, hij]⟩,
      fun i _ ↦ hutilde_pos i, fun j _ ↦ hvtilde_pos j, ?_⟩
    ext w
    rcases w with p | i | j
    · simp [alg3Seq, margEmbed]
    · simp [alg3Seq, margEmbed]
    · simp [alg3Seq, margEmbed]
  | succ k ih =>
    obtain ⟨hTk_pos, huk_pos, hvk_pos, hemb_k⟩ := ih
    let T_k := (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1
    let u_k := (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1
    let v_k := (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2
    let c₁ := alg3RowMult utilde I γ₁ T_k u_k
    let u_next : ι → ℝ := fun i ↦ if i ∈ I then u_k i else (c₁ i) ^ (-1 / γ₁ i) * u_k i
    let T_mid : Matrix ι κ ℝ := Matrix.of fun i j ↦ if (i, j) ∈ Z then c₁ i * T_k i j else 0
    have hrow_sweep : ∀ r ≤ Fintype.card ι,
        let T_r : Matrix ι κ ℝ := Matrix.of fun i j ↦
          if (i, j) ∈ Z then (if (eι i).val < r then c₁ i else 1) * T_k i j else 0
        let u_r : ι → ℝ := fun i ↦
          if (eι i).val < r then u_next i else u_k i
        T_r ∈ PosSupportPlans Z ∧ (∀ i ∉ I, 0 < u_r i) ∧
        cyclicKLSeq hAss xtilde (k * N + r) =
          margEmbed Z I J T_r (fun i ↦ u_r i.1) (fun j ↦ v_k j.1) := by
      intro r hr
      induction r with
      | zero =>
        refine ⟨?_, fun i hi ↦ by simpa using huk_pos i hi, ?_⟩
        · convert hTk_pos using 1
          ext i j
          dsimp only [T_k, Matrix.of_apply]
          by_cases hij : (i, j) ∈ Z
          · simp [hij]
          · have h0 := hTk_pos.2 i j hij
            simp [hij, h0]
        · rw [Nat.add_zero, ← hemb_k]
          ext w
          rcases w with p | i | j
          · simp [margEmbed, T_k]
          · simp [margEmbed, u_k]
          · simp [margEmbed, v_k]
      | succ r ihr =>
        obtain ⟨hTr_pos, hur_pos, hemb_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hr_lt : r < Fintype.card ι := hr
        let i_r : ι := eι.symm ⟨r, hr_lt⟩
        have hmod : (k * N + r) % N = r := by
          rw [mul_comm k N, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        let l_r : Fin N := ⟨(k * N + r) % N, Nat.mod_lt _ hN_pos⟩
        have hl_r : (margConstraintEquiv ι κ).symm l_r = Sum.inl i_r := by
          have hl_eq : l_r = ⟨r, by omega⟩ := Fin.ext hmod
          rw [hl_eq]
          exact margConstraintEquiv_symm_inl r hr_lt
        have hc₁_eq : alg3RowMult utilde I γ₁
            (Matrix.of fun i j ↦
              if (i, j) ∈ Z then (if (eι i).val < r then c₁ i else 1) * T_k i j else 0)
            (fun i ↦ if (eι i).val < r then u_next i else u_k i) i_r = c₁ i_r := by
          have hnot_lt : ¬ (eι i_r).val < r := by simp [i_r]
          have hsum_eq : (∑ j : κ,
              (Matrix.of fun i j ↦
                if (i, j) ∈ Z then (if (eι i).val < r then c₁ i else 1) * T_k i j else 0) i_r j) =
              ∑ j : κ, T_k i_r j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [T_k, Matrix.of_apply]
            by_cases hij : (i_r, j) ∈ Z
            · simp [hij, hnot_lt]
            · have h0 := hTk_pos.2 i_r j hij
              simp [hij, h0]
          unfold alg3RowMult
          rw [hsum_eq]
          simp only [hnot_lt, ↓reduceIte]
          rfl
        have hstep := klProjection_row_step hutilde_pos hγ₁_pos hγ₂_pos hZ_ne hAss hl_r
          hTr_pos hur_pos hvk_pos
        rw [hc₁_eq] at hstep
        obtain ⟨_, hTr1_pos, hur1_pos, hproj_r⟩ := hstep
        have hT_succ : (Matrix.of fun i j ↦
            if (i, j) ∈ Z then (if (eι i).val < r + 1 then c₁ i else 1) * T_k i j else 0) =
            Matrix.of fun i j ↦
              if (i, j) ∈ Z then
                (if i = i_r then c₁ i_r else 1) *
                  (Matrix.of fun i' j' ↦
                    if (i', j') ∈ Z then
                      (if (eι i').val < r then c₁ i' else 1) * T_k i' j' else 0) i j
              else 0 := by
          ext i j
          dsimp only [Matrix.of_apply]
          by_cases hij : (i, j) ∈ Z
          · simp only [ite_eq_left hij]
            by_cases hi : i = i_r
            · subst hi
              have hval : (eι i_r).val = r := by simp [i_r]
              simp [hval]
            · have hval : (eι i).val ≠ r :=
                fun h ↦ hi (eι.injective (Fin.ext (by simpa [i_r] using h)))
              have hlt_iff : (eι i).val < r + 1 ↔ (eι i).val < r := by omega
              simp [hi, hlt_iff]
          · simp [hij]
        have hu_succ : (fun i ↦ if (eι i).val < r + 1 then u_next i else u_k i) =
            fun i ↦
              if i = i_r then
                (if i ∈ I then (if (eι i).val < r then u_next i else u_k i)
                 else (c₁ i_r) ^ (-1 / γ₁ i) * (if (eι i).val < r then u_next i else u_k i))
              else (if (eι i).val < r then u_next i else u_k i) := by
          ext i
          by_cases hi : i = i_r
          · subst hi
            have hval : (eι i_r).val = r := by simp [i_r]
            simp [hval, u_next]
          · have hval : (eι i).val ≠ r :=
              fun h ↦ hi (eι.injective (Fin.ext (by simpa [i_r] using h)))
            have hlt_iff : (eι i).val < r + 1 ↔ (eι i).val < r := by omega
            simp [hi, hlt_iff]
        refine ⟨hT_succ ▸ hTr1_pos, fun i hi ↦ ?_, ?_⟩
        · rw [hu_succ]
          exact hur1_pos i hi
        · rw [Nat.add_succ, cyclicKLSeq_succ, hemb_r]
          change klProjection hAss l_r _ = _
          rw [hproj_r, ← hT_succ, ← hu_succ]
    obtain ⟨hTmid_pos, hunext_pos, hemb_mid⟩ := hrow_sweep (Fintype.card ι) le_rfl
    have hTmid_eq : (Matrix.of fun i j ↦
        if (i, j) ∈ Z then (if (eι i).val < Fintype.card ι then c₁ i else 1) * T_k i j else 0) =
        T_mid := by
      ext i j
      dsimp only [T_mid, Matrix.of_apply]
      simp [(eι i).isLt]
    have hunext_eq :
        (fun i ↦ if (eι i).val < Fintype.card ι then u_next i else u_k i) = u_next := by
      ext i
      simp [(eι i).isLt]
    rw [hTmid_eq] at hTmid_pos
    rw [hunext_eq] at hunext_pos
    rw [hTmid_eq, hunext_eq] at hemb_mid
    let c₂ := alg3ColMult vtilde J γ₂ T_k v_k c₁
    let v_next : κ → ℝ := fun j ↦ if j ∈ J then v_k j else (c₂ j) ^ (-1 / γ₂ j) * v_k j
    have hcol_sweep : ∀ s ≤ Fintype.card κ,
        let T_s : Matrix ι κ ℝ := Matrix.of fun i j ↦
          if (i, j) ∈ Z then T_mid i j * (if (eκ j).val < s then c₂ j else 1) else 0
        let v_s : κ → ℝ := fun j ↦
          if (eκ j).val < s then v_next j else v_k j
        T_s ∈ PosSupportPlans Z ∧ (∀ j ∉ J, 0 < v_s j) ∧
        cyclicKLSeq hAss xtilde (k * N + Fintype.card ι + s) =
          margEmbed Z I J T_s (fun i ↦ u_next i.1) (fun j ↦ v_s j.1) := by
      intro s hs
      induction s with
      | zero =>
        refine ⟨?_, fun j hj ↦ by simpa using hvk_pos j hj, ?_⟩
        · convert hTmid_pos using 1
          ext i j
          dsimp only [Matrix.of_apply]
          by_cases hij : (i, j) ∈ Z
          · simp [hij]
          · have h0 := hTmid_pos.2 i j hij
            simp [hij, h0]
        · rw [Nat.add_zero, hemb_mid]
          ext w
          rcases w with p | i | j
          · simp [margEmbed, T_mid]
          · simp [margEmbed]
          · simp [margEmbed]
      | succ s ihs =>
        obtain ⟨hTs_pos, hvs_pos, hemb_s⟩ := ihs (Nat.le_of_succ_le hs)
        have hs_lt : s < Fintype.card κ := hs
        let j_s : κ := eκ.symm ⟨s, hs_lt⟩
        have hmod : (k * N + Fintype.card ι + s) % N = Fintype.card ι + s := by
          rw [add_assoc, mul_comm k N, Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt (by omega)
        let l_s : Fin N := ⟨(k * N + Fintype.card ι + s) % N, Nat.mod_lt _ hN_pos⟩
        have hl_s : (margConstraintEquiv ι κ).symm l_s = Sum.inr j_s := by
          have hl_eq : l_s = ⟨Fintype.card ι + s, by omega⟩ := Fin.ext hmod
          rw [hl_eq]
          exact margConstraintEquiv_symm_inr s hs_lt
        have hc₂_eq : (if j_s ∈ J then
              vtilde j_s / ∑ i : ι,
                (Matrix.of fun i j ↦
                  if (i, j) ∈ Z then T_mid i j * (if (eκ j).val < s then c₂ j else 1) else 0) i j_s
            else
              ((if (eκ j_s).val < s then v_next j_s else v_k j_s) / ∑ i : ι,
                (Matrix.of fun i j ↦
                  if (i, j) ∈ Z then
                    T_mid i j * (if (eκ j).val < s then c₂ j else 1)
                  else 0) i j_s) ^
                (γ₂ j_s / (1 + γ₂ j_s))) = c₂ j_s := by
          have hnot_lt : ¬ (eκ j_s).val < s := by simp [j_s]
          have hsum_eq : (∑ i : ι,
              (Matrix.of fun i j ↦
                if (i, j) ∈ Z then T_mid i j * (if (eκ j).val < s then c₂ j else 1) else 0) i j_s) =
              ∑ i : ι, c₁ i * T_k i j_s := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [T_mid, T_k, Matrix.of_apply]
            by_cases hij : (i, j_s) ∈ Z
            · simp [hij, hnot_lt]
            · have h0 := hTk_pos.2 i j_s hij
              simp [hij, h0]
          rw [hsum_eq]
          simp only [hnot_lt, ↓reduceIte]
          rfl
        have hstep := klProjection_col_step hvtilde_pos hγ₁_pos hγ₂_pos hZ_ne hAss hl_s
          hTs_pos hunext_pos hvs_pos
        rw [hc₂_eq] at hstep
        obtain ⟨_, hTs1_pos, hvs1_pos, hproj_s⟩ := hstep
        have hT_succ : (Matrix.of fun i j ↦
            if (i, j) ∈ Z then T_mid i j * (if (eκ j).val < s + 1 then c₂ j else 1) else 0) =
            Matrix.of fun i j ↦
              if (i, j) ∈ Z then
                (Matrix.of fun i' j' ↦
                  if (i', j') ∈ Z then
                    T_mid i' j' * (if (eκ j').val < s then c₂ j' else 1) else 0) i j *
                  (if j = j_s then c₂ j_s else 1)
              else 0 := by
          ext i j
          dsimp only [Matrix.of_apply]
          by_cases hij : (i, j) ∈ Z
          · simp only [ite_eq_left hij]
            by_cases hj : j = j_s
            · subst hj
              have hval : (eκ j_s).val = s := by simp [j_s]
              simp [hval]
            · have hval : (eκ j).val ≠ s :=
                fun h ↦ hj (eκ.injective (Fin.ext (by simpa [j_s] using h)))
              have hlt_iff : (eκ j).val < s + 1 ↔ (eκ j).val < s := by omega
              simp [hj, hlt_iff]
          · simp [hij]
        have hv_succ : (fun j ↦ if (eκ j).val < s + 1 then v_next j else v_k j) =
            fun j ↦
              if j = j_s then
                (if j ∈ J then (if (eκ j).val < s then v_next j else v_k j)
                 else (c₂ j_s) ^ (-1 / γ₂ j) * (if (eκ j).val < s then v_next j else v_k j))
              else (if (eκ j).val < s then v_next j else v_k j) := by
          ext j
          by_cases hj : j = j_s
          · subst hj
            have hval : (eκ j_s).val = s := by simp [j_s]
            simp [hval, v_next]
          · have hval : (eκ j).val ≠ s :=
              fun h ↦ hj (eκ.injective (Fin.ext (by simpa [j_s] using h)))
            have hlt_iff : (eκ j).val < s + 1 ↔ (eκ j).val < s := by omega
            simp [hj, hlt_iff]
        refine ⟨hT_succ ▸ hTs1_pos, fun j hj ↦ ?_, ?_⟩
        · rw [hv_succ]
          exact hvs1_pos j hj
        · rw [Nat.add_succ, cyclicKLSeq_succ, hemb_s]
          change klProjection hAss l_s _ = _
          rw [hproj_s, ← hT_succ, ← hv_succ]
    obtain ⟨hTnext_pos, hvnext_pos, hemb_next⟩ := hcol_sweep (Fintype.card κ) le_rfl
    have hTnext_eq : (Matrix.of fun i j ↦
        if (i, j) ∈ Z then T_mid i j * (if (eκ j).val < Fintype.card κ then c₂ j else 1) else 0) =
        (alg3Seq Z K utilde vtilde I J γ₁ γ₂ (k + 1)).1 := by
      ext i j
      by_cases hij : (i, j) ∈ Z
      · simp [alg3Seq, T_mid, Matrix.of_apply, hij, c₁, c₂, T_k, u_k, v_k]
      · simp [alg3Seq, T_mid, Matrix.of_apply, hij]
    have hvnext_eq : (fun j ↦ if (eκ j).val < Fintype.card κ then v_next j else v_k j) =
        (alg3Seq Z K utilde vtilde I J γ₁ γ₂ (k + 1)).2.2 := by
      ext j
      simp [alg3Seq, (eκ j).isLt, v_next, c₂, T_k, v_k, c₁, u_k]
    have hunext_alg3 : u_next = (alg3Seq Z K utilde vtilde I J γ₁ γ₂ (k + 1)).2.1 := rfl
    rw [hTnext_eq] at hTnext_pos
    rw [hvnext_eq] at hvnext_pos
    rw [hTnext_eq, hvnext_eq, hunext_alg3] at hemb_next
    refine ⟨hTnext_pos, hunext_alg3 ▸ hunext_pos, hvnext_pos, ?_⟩
    change _ = cyclicKLSeq hAss xtilde ((k + 1) * N)
    have hidx : (k + 1) * N = k * N + Fintype.card ι + Fintype.card κ := by
      dsimp only [N]
      ring
    rw [hidx, hemb_next]

/-- **Convergence of Algorithm 3** (`arXiv:2606.26739`, Section 5.1--5.2): under positive data on
`Z` (`K_{ij} > 0` on `Z`, `\tilde{u}_i > 0`, `\tilde{v}_j > 0`, `\gamma_{1i}, \gamma_{2j} > 0`),
nonempty rows and columns of `Z`, and the interior-feasibility condition of Lemma 2b, the
iterates `(T(k), u(k), v(k))` of Algorithm 3 (`alg3Seq`) converge to the unique optimal
transport plan `T^*` of `\eqref{eq:GenOpt}` and its relaxed row/column marginals. -/
theorem tendsto_alg3Seq_and_isMinOn
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ Z, 0 < K p.1 p.2)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    (hint : ∀ p ∈ Z, ∃ T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J, 0 < T p.1 p.2)
    [Nonempty ι] [Nonempty κ] :
    ∃ Tstar ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J,
      (∀ i j, Tendsto (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j)
        atTop (nhds (Tstar i j))) ∧
      (∀ i ∉ I, Tendsto (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i)
        atTop (nhds (∑ j : κ, Tstar i j))) ∧
      (∀ j ∉ J, Tendsto (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2 j)
        atTop (nhds (∑ i : ι, Tstar i j))) ∧
      IsMinOn (relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂)
        (RelaxedMarginalsFeasibleSet Z utilde vtilde I J) Tstar := by
  let e := margConstraintEquiv ι κ
  let W := {p // p ∈ Z} ⊕ {i : ι // i ∉ I} ⊕ {j : κ // j ∉ J}
  let xtilde : W → ℝ := margEmbed Z I J K (fun i ↦ utilde i.1) (fun j ↦ vtilde j.1)
  let γ_vec : W → ℝ := margGamma Z I J γ₁ γ₂
  have hxtilde_pos : xtilde ∈ PosOrthant W := by
    rintro (p | i | j)
    · exact hK p.1 p.2
    · exact hutilde_pos i.1
    · exact hvtilde_pos j.1
  have hγ_pos : ∀ w : W, 0 < γ_vec w := by
    rintro (p | i | j)
    · exact zero_lt_one
    · exact hγ₁_pos i.1 i.2
    · exact hγ₂_pos j.1 j.2
  have hN_pos : 0 < Fintype.card ι + Fintype.card κ := by
    have := Fintype.card_pos (α := ι)
    omega
  have : NeZero (Fintype.card ι + Fintype.card κ) := ⟨hN_pos.ne'⟩
  have hAss := hasInteriorKLProjections_marg hK hγ₁_pos hγ₂_pos hZ_ne hint
  have h_embed_mem : ∀ M ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J,
      margEmbed Z I J M (fun i ↦ ∑ j : κ, M i.1 j) (fun j ↦ ∑ i : ι, M i j.1) ∈
        NonnegOrthant W ∩
          {w | ∀ l : Fin (Fintype.card ι + Fintype.card κ),
            ∑ u : W, margA Z I J (e.symm l) u * w u = margB utilde vtilde I J (e.symm l)} := by
    intro M hM
    refine ⟨?_, fun l ↦ ?_⟩
    · rintro (q | i | j)
      · exact hM.1.1 q.1.1 q.1.2
      · exact Finset.sum_nonneg fun j _ ↦ hM.1.1 i.1 j
      · exact Finset.sum_nonneg fun i _ ↦ hM.1.1 i j.1
    · rcases hsym : e.symm l with i | j
      · rw [marg_sum_formula]
        dsimp only [margB]
        by_cases hi : i ∈ I
        · simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero]
          rw [← row_sum_eq_filter_Z hM.1.2]
          exact hM.2.1 i hi
        · simp only [dite_eq_left hi, ite_eq_right hi]
          rw [← row_sum_eq_filter_Z hM.1.2, sub_self]
      · rw [marg_sum_formula]
        dsimp only [margB]
        by_cases hj : j ∈ J
        · simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero]
          rw [← col_sum_eq_filter_Z hM.1.2]
          exact hM.2.2 j hj
        · simp only [dite_eq_left hj, ite_eq_right hj]
          rw [← col_sum_eq_filter_Z hM.1.2, sub_self]
  obtain ⟨j₀, hj₀⟩ := hZ_ne.1 (Classical.arbitrary ι)
  obtain ⟨T₀, hT₀_mem, _⟩ := hint (Classical.arbitrary ι, j₀) hj₀
  have hz₀_mem := h_embed_mem T₀ hT₀_mem
  obtain ⟨wstar, hwstar_nonneg, hwstar_lim, hwstar_eq, hwstar_min⟩ :=
    tendsto_cyclicKLSeq_and_isMinOn hγ_pos hAss hxtilde_pos ⟨_, hz₀_mem.1, hz₀_mem.2⟩
  let Tstar : Matrix ι κ ℝ := Matrix.of fun i j ↦
    if h : (i, j) ∈ Z then wstar (Sum.inl ⟨(i, j), h⟩) else 0
  have hTstar_allow : Tstar ∈ AllowablePlans Z := by
    refine ⟨fun i j ↦ ?_, fun i j hij ↦ by dsimp [Tstar]; exact dite_eq_right hij⟩
    dsimp [Tstar]; split_ifs with h
    · exact hwstar_nonneg (Sum.inl ⟨(i, j), h⟩)
    · exact le_rfl
  have hTstar_rel : SatisfiesRelaxedMarginals utilde vtilde I J Tstar := by
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [row_sum_eq_filter_Z hTstar_allow.2]
      have h1 := hwstar_eq (e (Sum.inl i))
      dsimp only [e] at h1
      simp only [Equiv.symm_apply_apply] at h1
      have hw_decomp : wstar = margEmbed Z I J Tstar
          (fun i' ↦ wstar (Sum.inr (Sum.inl i'))) (fun j' ↦ wstar (Sum.inr (Sum.inr j'))) := by
        ext x; rcases x with q | i' | j'
        · simp [margEmbed, Tstar]
        · rfl
        · rfl
      rw [hw_decomp, marg_sum_formula] at h1
      dsimp [margB] at h1
      simp only [dite_eq_right (not_not.mpr hi), ite_eq_left hi, sub_zero] at h1
      exact h1
    · rw [col_sum_eq_filter_Z hTstar_allow.2]
      have h1 := hwstar_eq (e (Sum.inr j))
      dsimp only [e] at h1
      simp only [Equiv.symm_apply_apply] at h1
      have hw_decomp : wstar = margEmbed Z I J Tstar
          (fun i' ↦ wstar (Sum.inr (Sum.inl i'))) (fun j' ↦ wstar (Sum.inr (Sum.inr j'))) := by
        ext x; rcases x with q | i' | j'
        · simp [margEmbed, Tstar]
        · rfl
        · rfl
      rw [hw_decomp, marg_sum_formula] at h1
      dsimp [margB] at h1
      simp only [dite_eq_right (not_not.mpr hj), ite_eq_left hj, sub_zero] at h1
      exact h1
  have hu_wstar : ∀ (i : ι) (hi : i ∉ I),
      wstar (Sum.inr (Sum.inl ⟨i, hi⟩)) = ∑ j : κ, Tstar i j := by
    intro i hi
    rw [row_sum_eq_filter_Z hTstar_allow.2]
    have h1 := hwstar_eq (e (Sum.inl i))
    dsimp only [e] at h1
    simp only [Equiv.symm_apply_apply] at h1
    have hw_decomp : wstar = margEmbed Z I J Tstar
        (fun i' ↦ wstar (Sum.inr (Sum.inl i'))) (fun j' ↦ wstar (Sum.inr (Sum.inr j'))) := by
      ext x; rcases x with q | i' | j'
      · simp [margEmbed, Tstar]
      · rfl
      · rfl
    rw [hw_decomp, marg_sum_formula] at h1
    dsimp [margB] at h1
    simp only [dite_eq_left hi, ite_eq_right hi] at h1
    exact (sub_eq_zero.mp h1).symm
  have hv_wstar : ∀ (j : κ) (hj : j ∉ J),
      wstar (Sum.inr (Sum.inr ⟨j, hj⟩)) = ∑ i : ι, Tstar i j := by
    intro j hj
    rw [col_sum_eq_filter_Z hTstar_allow.2]
    have h1 := hwstar_eq (e (Sum.inr j))
    dsimp only [e] at h1
    simp only [Equiv.symm_apply_apply] at h1
    have hw_decomp : wstar = margEmbed Z I J Tstar
        (fun i' ↦ wstar (Sum.inr (Sum.inl i'))) (fun j' ↦ wstar (Sum.inr (Sum.inr j'))) := by
      ext x; rcases x with q | i' | j'
      · simp [margEmbed, Tstar]
      · rfl
      · rfl
    rw [hw_decomp, marg_sum_formula] at h1
    dsimp [margB] at h1
    simp only [dite_eq_left hj, ite_eq_right hj] at h1
    exact (sub_eq_zero.mp h1).symm
  have hsubseq : Tendsto (fun k : ℕ ↦ k * (Fintype.card ι + Fintype.card κ)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right _ hab) fun b ↦
      ⟨b, Nat.le_mul_of_pos_right b hN_pos⟩
  have hemb_all := alg3Seq_embed_eq_cyclicKLSeq (K := K) hK hutilde_pos hvtilde_pos
    hγ₁_pos hγ₂_pos hZ_ne hAss
  refine ⟨Tstar, ⟨hTstar_allow, hTstar_rel⟩, fun i j ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · by_cases hij : (i, j) ∈ Z
    · have hcoord : Tendsto
          (fun k ↦ cyclicKLSeq hAss xtilde (k * (Fintype.card ι + Fintype.card κ))
            (Sum.inl ⟨(i, j), hij⟩))
          atTop (nhds (wstar (Sum.inl ⟨(i, j), hij⟩))) :=
        ((tendsto_pi_nhds.mp hwstar_lim) (Sum.inl ⟨(i, j), hij⟩)).comp hsubseq
      have heq : (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j) =
          fun k ↦ cyclicKLSeq hAss xtilde (k * (Fintype.card ι + Fintype.card κ))
            (Sum.inl ⟨(i, j), hij⟩) := by
        ext k
        exact congrFun (hemb_all k).2.2.2 (Sum.inl ⟨(i, j), hij⟩)
      rw [heq]
      simpa [Tstar, hij] using hcoord
    · have heq : (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 i j) = fun _ ↦ 0 := by
        ext k; cases k <;> simp [alg3Seq, hij]
      rw [heq]
      simp [Tstar, hij]
  · have hcoord := ((tendsto_pi_nhds.mp hwstar_lim) (Sum.inr (Sum.inl ⟨i, hi⟩))).comp hsubseq
    have heq : (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.1 i) =
        fun k ↦ cyclicKLSeq hAss xtilde (k * (Fintype.card ι + Fintype.card κ))
          (Sum.inr (Sum.inl ⟨i, hi⟩)) := by
      ext k
      exact congrFun (hemb_all k).2.2.2 (Sum.inr (Sum.inl ⟨i, hi⟩))
    rw [heq, ← hu_wstar i hi]
    exact hcoord
  · have hcoord := ((tendsto_pi_nhds.mp hwstar_lim) (Sum.inr (Sum.inr ⟨j, hj⟩))).comp hsubseq
    have heq : (fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).2.2 j) =
        fun k ↦ cyclicKLSeq hAss xtilde (k * (Fintype.card ι + Fintype.card κ))
          (Sum.inr (Sum.inr ⟨j, hj⟩)) := by
      ext k
      exact congrFun (hemb_all k).2.2.2 (Sum.inr (Sum.inr ⟨j, hj⟩))
    rw [heq, ← hv_wstar j hj]
    exact hcoord
  · have h_weighted_eq : ∀ (M : Matrix ι κ ℝ), M ∈ AllowablePlans Z →
        weightedKL γ_vec
          (margEmbed Z I J M (fun i ↦ ∑ j : κ, M i.1 j) (fun j ↦ ∑ i : ι, M i j.1)) xtilde =
        relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ M := by
      intro M _
      rw [weightedKL_def, Fintype.sum_sum_type, Fintype.sum_sum_type, relaxedMarginalsObj,
        matrixKL_def, add_assoc]
      congr 1
      · rw [← Finset.sum_attach Z]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp [γ_vec, margGamma, margEmbed, xtilde]
      · congr 1
        · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ I))
            (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
            (fun i ↦ γ₁ i * klDivergenceScalar (∑ j : κ, M i j) (utilde i))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [γ_vec, margGamma, margEmbed, xtilde]
        · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ J))
            (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
            (fun j ↦ γ₂ j * klDivergenceScalar (∑ i : ι, M i j) (vtilde j))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [γ_vec, margGamma, margEmbed, xtilde]
    have hwstar_embed : wstar =
        margEmbed Z I J Tstar (fun i ↦ ∑ j : κ, Tstar i.1 j) (fun j ↦ ∑ i : ι, Tstar i j.1) := by
      ext x; rcases x with q | i | j
      · simp [margEmbed, Tstar]
      · exact hu_wstar i.1 i.2
      · exact hv_wstar j.1 j.2
    intro M hM
    have hle : weightedKL γ_vec wstar xtilde ≤
        weightedKL γ_vec
          (margEmbed Z I J M (fun i ↦ ∑ j : κ, M i.1 j) (fun j ↦ ∑ i : ι, M i j.1)) xtilde :=
      hwstar_min (h_embed_mem M hM)
    rw [hwstar_embed, h_weighted_eq Tstar hTstar_allow, h_weighted_eq M hM.1] at hle
    exact hle

/-- **Convergence of Algorithm 4** (`arXiv:2606.26739`, Section 5.1--5.2): under the hypotheses of
`tendsto_alg3Seq_and_isMinOn` (with `K_{ij} = 0` outside `Z`), the dual-scaling transport plans
`T(k)_{ij} = d_{1i}(k) K_{ij} d_{2j}(k)` generated by Algorithm 4 (`alg4PlanSeq`) converge to
the unique minimizer `T^*` of `\eqref{eq:GenOpt}`. -/
theorem tendsto_alg4PlanSeq_and_isMinOn
    {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    (hK : ∀ p ∈ Z, 0 < K p.1 p.2) (hK_zero : ∀ i j, (i, j) ∉ Z → K i j = 0)
    {utilde : ι → ℝ} {vtilde : κ → ℝ} (hutilde_pos : ∀ i : ι, 0 < utilde i)
    (hvtilde_pos : ∀ j : κ, 0 < vtilde j)
    {I : Finset ι} {J : Finset κ} {γ₁ : ι → ℝ} {γ₂ : κ → ℝ}
    (hγ₁_pos : ∀ i ∉ I, 0 < γ₁ i) (hγ₂_pos : ∀ j ∉ J, 0 < γ₂ j)
    (hZ_ne : HasNonemptyRowsCols Z)
    (hint : ∀ p ∈ Z, ∃ T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J, 0 < T p.1 p.2)
    [Nonempty ι] [Nonempty κ] :
    ∃ Tstar ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J,
      (∀ i j, Tendsto (fun k ↦ alg4PlanSeq Z K utilde vtilde I J γ₁ γ₂ k i j)
        atTop (nhds (Tstar i j))) ∧
      IsMinOn (relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂)
        (RelaxedMarginalsFeasibleSet Z utilde vtilde I J) Tstar := by
  obtain ⟨Tstar, hTstar_mem, hT_lim, _, _, hTstar_min⟩ :=
    tendsto_alg3Seq_and_isMinOn (K := K) hK hutilde_pos hvtilde_pos
      hγ₁_pos hγ₂_pos hZ_ne hint
  have hseq_eq : alg4PlanSeq Z K utilde vtilde I J γ₁ γ₂ =
      fun k ↦ (alg3Seq Z K utilde vtilde I J γ₁ γ₂ k).1 :=
    funext fun k ↦ (alg4PlanSeq_eq_alg3Seq hK hK_zero hutilde_pos hvtilde_pos
      hγ₁_pos hγ₂_pos hZ_ne k).2.2.1
  rw [hseq_eq]
  exact ⟨Tstar, hTstar_mem, hT_lim, hTstar_min⟩

end MarginalConvergence

end Papers.arxiv_2606_26739

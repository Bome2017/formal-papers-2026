module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39659.SpectralOrder

/-!
# Section 2: Unitary Equivalence and Trace Equalities for the Spectral Order

This module formalizes all results, proofs, corollaries, and examples of Section 2 of
Aouichaoui and Lee, *A Grassmann formula for the spectral order of matrices* (`arXiv:2609.39659`):

1. **Projection lattice compatibility (`spectralJoin_eq_projJoin`, `spectralMeet_eq_projMeet`)**:
   for orthogonal projections $P, Q$, Olson's spectral join and meet coincide with $P \vee Q$ and
   $P \wedge Q$.
2. **Theorem 2.1 (`unitarilyEquiv_fromBlocks_spectralJoin_spectralMeet`,
   equation `(2.3)`)**: for every $A, B \in \mathbb{M}_n^{\mathrm{h}}$,
   $(A \vee B) \oplus (A \wedge B) \simeq A \oplus B$.
3. **Spectrum inclusion and functional calculus trace identity (`spectrum_spectralJoin_subset`,
   `spectrum_spectralMeet_subset`, `unitarilyEquiv_fromBlocks_cfc_spectralJoin_spectralMeet`,
   `trace_cfc_spectralJoin_add_trace_cfc_spectralMeet`, equation `(2.4)`)**:
   $\sigma_{\mathbb{R}}(A \vee B), \sigma_{\mathbb{R}}(A \wedge B) \subseteq
   \sigma_{\mathbb{R}}(A) \cup \sigma_{\mathbb{R}}(B)$,
   $f(A \vee B) \oplus f(A \wedge B) \simeq f(A) \oplus f(B)$, and
   $\mathrm{Tr}\,f(A \vee B) + \mathrm{Tr}\,f(A \wedge B) = \mathrm{Tr}\,f(A) + \mathrm{Tr}\,f(B)$.
4. **Corollary 2.2 (`trace_add_sub_trace_spectralJoin`,
   `trace_spectralJoin_eq_trace_add_iff_spectralMeet_eq_zero`,
   `trace_spectralJoin_eq_trace_add_iff_matRange_inf_eq_bot`,
   equation `(2.5)`)**: for $A, B \in \mathbb{M}_n^+$,
   $\mathrm{Tr}(A + B) - \mathrm{Tr}(A \vee B) = \mathrm{Tr}(A \wedge B)$, and
   $\mathrm{Tr}(A \vee B) = \mathrm{Tr}(A + B) \iff A \wedge B = 0 \iff
   \mathrm{Ran}\,A \cap \mathrm{Ran}\,B = \{0\}$.
5. **Finite-family recursion `(2.6)` (`familyJoinSeq`, `familyMeetSeq`, `familyJoinMeetBlock`) and
   Corollary 2.3 (`unitarilyEquiv_blockDiagonal_familyJoinMeetBlock`,
   `trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq`,
   equations `(2.7)`–`(2.8)`)**:
   $C_m \oplus D_2 \oplus \cdots \oplus D_m \simeq A_1 \oplus \cdots \oplus A_m$ and
   $\mathrm{Tr}\,f(C_m) + \sum_{j=2}^m \mathrm{Tr}\,f(D_j) = \sum_{j=1}^m \mathrm{Tr}\,f(A_j)$.
6. **Corollary 2.4 (`trace_sum_sub_trace_familyJoinSeq`,
   `trace_familyJoinSeq_eq_trace_sum_iff_forall_familyMeetSeq_eq_zero`,
   `trace_familyJoinSeq_eq_trace_sum_iff_iSupIndep_matRange`,
   equation `(2.9)`)**: for $A_1, \dots, A_m \in \mathbb{M}_n^+$,
   $\mathrm{Tr}\,S - \mathrm{Tr}\,C = \sum_{j=2}^m \mathrm{Tr}\,D_j$, and
   $\mathrm{Tr}\,C = \mathrm{Tr}\,S \iff D_2 = \cdots = D_m = 0 \iff
   \mathrm{Ran}\,A_1 + \cdots + \mathrm{Ran}\,A_m$ is an algebraic direct sum (`iSupIndep`).
7. **Three-projection counterexample (`projExampleP`, `projExampleQ`, `projExampleR`)**:
   three rank-one projections in $\mathbb{M}_2(\mathbb{K})$ whose ranges have pairwise zero
   intersections while $P \vee Q \vee R = I_2$ and
   $\mathrm{Tr}(P \vee Q \vee R) = 2 < 3 = \mathrm{Tr}(P + Q + R)$.
-/

public section

noncomputable section

open Matrix Filter Set Topology
open scoped BigOperators Finset InnerProductSpace MatrixOrder ComplexOrder Polynomial

namespace Papers.arxiv_2609_39659

variable {𝕜 n : Type*} [RCLike 𝕜]

/-! ### 1. Projection Lattice Compatibility -/

section ProjectionCompatibility

variable [Fintype n] [DecidableEq n]

/-- For an orthogonal projection $P$, its spectral projection $E_P(t)$ equals $1$ for $t < 0$,
$P$ for $0 \le t < 1$, and $0$ for $1 \le t$. -/
theorem spectralProj_of_isStarProjection {P : Matrix n n 𝕜} (hP : IsStarProjection P) (t : ℝ) :
    spectralProj P t = if t < 0 then 1 else if t < 1 then P else 0 := by
  have hspec : ∀ x ∈ spectrum ℝ P, x = 0 ∨ x = 1 := by
    intro x hx
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact Matrix.isStarProjection_eigenvalues_eq_zero_or_one hP i
  split_ifs with ht0 ht1
  · refine spectralProj_eq_one_of_forall_lt hP.isHermitian fun μ hμ ↦ ?_
    rcases hspec μ hμ with rfl | rfl <;> linarith
  · rw [spectralProj_def]
    conv_rhs => rw [← cfc_id ℝ P hP.isHermitian.isSelfAdjoint]
    refine cfc_congr fun x hx ↦ ?_
    rcases hspec x hx with rfl | rfl
    · rw [Set.indicator_of_notMem (not_lt.mpr (not_lt.mp ht0)), id_eq]
    · rw [Set.indicator_of_mem ht1, Pi.one_apply, id_eq]
  · refine spectralProj_eq_zero_of_forall_le fun μ hμ ↦ ?_
    rcases hspec μ hμ with rfl | rfl <;> linarith

/-- For orthogonal projections $P, Q$, Olson's spectral join $P \vee Q$ coincides with the
projection lattice join `projJoin P Q`. -/
theorem spectralJoin_eq_projJoin {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    spectralJoin P Q = projJoin P Q := by
  rw [eq_iff_forall_spectralProj_eq (isHermitian_spectralJoin P Q)
    (isStarProjection_projJoin P Q).isHermitian]
  intro t
  rw [spectralProj_spectralJoin hP.isHermitian hQ.isHermitian t,
    spectralProj_of_isStarProjection hP t, spectralProj_of_isStarProjection hQ t,
    spectralProj_of_isStarProjection (isStarProjection_projJoin P Q) t]
  split_ifs <;> simp [projJoin_one_one, projJoin_zero_zero]

/-- For orthogonal projections $P, Q$, Olson's spectral meet $P \wedge Q$ coincides with the
projection lattice meet `projMeet P Q`. -/
theorem spectralMeet_eq_projMeet {P Q : Matrix n n 𝕜}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    spectralMeet P Q = projMeet P Q := by
  rw [eq_iff_forall_spectralProj_eq (isHermitian_spectralMeet P Q)
    (isStarProjection_projMeet P Q).isHermitian]
  intro t
  rw [spectralProj_spectralMeet hP.isHermitian hQ.isHermitian t,
    spectralProj_of_isStarProjection hP t, spectralProj_of_isStarProjection hQ t,
    spectralProj_of_isStarProjection (isStarProjection_projMeet P Q) t]
  split_ifs <;> simp [projMeet_one_one, projMeet_zero_zero]

end ProjectionCompatibility

/-! ### 2. Direct-Sum Functional Calculus and Theorem 2.1 -/

private lemma isHermitian_fromBlocks_zero {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (fromBlocks X 0 0 Y).IsHermitian := by
  rw [Matrix.IsHermitian, fromBlocks_conjTranspose, hX.eq, hY.eq, conjTranspose_zero]

/-- A block-diagonal matrix `blockDiagonal M` is Hermitian whenever every diagonal block `M k`
is Hermitian. -/
theorem isHermitian_blockDiagonal {ι : Type*} [DecidableEq ι]
    {M : ι → Matrix n n 𝕜} (hM : ∀ k, (M k).IsHermitian) :
    (blockDiagonal M).IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [conjTranspose_apply, blockDiagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    simpa using (hM k).apply i j
  · have hlk : l ≠ k := fun h ↦ hkl h.symm
    simp [hkl, hlk]

section TwoMatrices

variable [Fintype n]

/-- A positive semidefinite matrix $M \in \mathbb{M}_n^+$ has trace zero if and only if $M = 0$. -/
theorem trace_eq_zero_iff_of_posSemidef {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    M.trace = 0 ↔ M = 0 := by
  let := Classical.decEq n
  refine ⟨fun htr ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hre : ∑ i : n, hM.isHermitian.eigenvalues i = 0 := by
    have h1 := congrArg RCLike.re hM.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, map_zero, map_sum] at h1
    simpa using h1.symm
  have heig : ∀ i : n, hM.isHermitian.eigenvalues i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hM.eigenvalues_nonneg j).mp hre i
      (Finset.mem_univ i)
  have hrank : (spectralProj M 0).rank = 0 := by
    rw [rank_spectralProj hM.isHermitian 0]
    simp [heig]
  have hfinrank : Module.finrank 𝕜 (matRange M) = 0 := by
    rw [matRange_eq_spectralSubspace_zero_of_posSemidef hM, ← matRange_spectralProj hM.isHermitian,
      ← rank_eq_finrank_matRange, hrank]
  have hbot : matRange M = ⊥ := Submodule.finrank_eq_zero.mp hfinrank
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  exact LinearMap.range_eq_bot.mp (matRange_def M ▸ hbot)

private lemma trace_fromBlocks_eq (X Y : Matrix n n 𝕜) :
    (fromBlocks X 0 0 Y).trace = X.trace + Y.trace := by
  simp [Matrix.trace, Matrix.diag]

variable [DecidableEq n]

/-- For any matrix $M \in \mathbb{M}_n(\mathbb{K})$, $\mathrm{Ran}\,M = \{0\}$ iff $M = 0$. -/
theorem matRange_eq_bot_iff {M : Matrix n n 𝕜} :
    matRange M = ⊥ ↔ M = 0 := by
  rw [matRange_def, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff Matrix.toEuclideanLin]

private lemma aeval_fromBlocks_zero (X Y : Matrix n n 𝕜) (q : ℝ[X]) :
    Polynomial.aeval (fromBlocks X 0 0 Y) q =
      fromBlocks (Polynomial.aeval X q) 0 0 (Polynomial.aeval Y q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq, fromBlocks_add]
  | monomial k c =>
    have hpow : ∀ m : ℕ,
        (fromBlocks X (0 : Matrix n n 𝕜) 0 Y) ^ m = fromBlocks (X ^ m) 0 0 (Y ^ m) := by
      intro m
      induction m with
      | zero => simp [fromBlocks_one]
      | succ m ihm => simp [pow_succ, ihm, fromBlocks_multiply]
    have halg : ∀ Z : Matrix n n 𝕜,
        (algebraMap ℝ (Matrix n n 𝕜)) c * Z = (c : 𝕜) • Z := fun Z ↦ by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    have halg2 :
        (algebraMap ℝ (Matrix (n ⊕ n) (n ⊕ n) 𝕜)) c * (fromBlocks X 0 0 Y) ^ k =
          (c : 𝕜) • (fromBlocks X 0 0 Y) ^ k := by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, Polynomial.aeval_X_pow, Polynomial.aeval_X_pow,
      halg2, halg, halg, hpow k, fromBlocks_smul, smul_zero]

/-- Continuous functional calculus commutes with block direct sum `fromBlocks X 0 0 Y` of Hermitian
matrices. -/
theorem cfc_fromBlocks {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks X 0 0 Y) = fromBlocks (cfc f X) 0 0 (cfc f Y) := by
  classical
  have hXY : (fromBlocks X 0 0 Y).IsHermitian := isHermitian_fromBlocks_zero hX hY
  set s : Finset ℝ :=
    (fromBlocks X 0 0 Y).finite_real_spectrum.toFinset ∪
      X.finite_real_spectrum.toFinset ∪ Y.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (s := (s : Set ℝ))) ht
  have h1 : cfc f (fromBlocks X 0 0 Y) = Polynomial.aeval (fromBlocks X 0 0 Y) q := by
    rw [← cfc_polynomial q (fromBlocks X 0 0 Y) hXY.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have h2 : cfc f X = Polynomial.aeval X q := by
    rw [← cfc_polynomial q X hX.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have h3 : cfc f Y = Polynomial.aeval Y q := by
    rw [← cfc_polynomial q Y hY.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  rw [h1, h2, h3, aeval_fromBlocks_zero]

/-- Spectral projection of a block direct sum `fromBlocks X 0 0 Y`:
$E_{X \oplus Y}(t) = E_X(t) \oplus E_Y(t)$. -/
theorem spectralProj_fromBlocks {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (t : ℝ) :
    spectralProj (fromBlocks X 0 0 Y) t =
      fromBlocks (spectralProj X t) 0 0 (spectralProj Y t) := by
  rw [spectralProj_def, spectralProj_def, spectralProj_def, cfc_fromBlocks hX hY]

/-- The rank of `spectralProj (fromBlocks X 0 0 Y) t` is the sum of the ranks of
`spectralProj X t` and `spectralProj Y t`. -/
theorem rank_spectralProj_fromBlocks {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (t : ℝ) :
    (spectralProj (fromBlocks X 0 0 Y) t).rank =
      (spectralProj X t).rank + (spectralProj Y t).rank := by
  have h1 := Matrix.isStarProjection_re_trace_eq_rank
    (isStarProjection_spectralProj (fromBlocks X 0 0 Y) t)
  have h2 := Matrix.isStarProjection_re_trace_eq_rank (isStarProjection_spectralProj X t)
  have h3 := Matrix.isStarProjection_re_trace_eq_rank (isStarProjection_spectralProj Y t)
  have htr : RCLike.re (spectralProj (fromBlocks X 0 0 Y) t).trace =
      ((spectralProj X t).rank : ℝ) + ((spectralProj Y t).rank : ℝ) := by
    rw [spectralProj_fromBlocks hX hY t, trace_fromBlocks_eq, map_add, h2, h3]
  rw [htr] at h1
  exact_mod_cast h1.symm

/-- **Theorem 2.1** (`\label{thm:two}`, equation `(2.3)`):
For every $A, B \in \mathbb{M}_n^{\mathrm{h}}$,
$$(A \vee B) \oplus (A \wedge B) \simeq A \oplus B.$$ -/
theorem unitarilyEquiv_fromBlocks_spectralJoin_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    UnitarilyEquiv
      (fromBlocks (spectralJoin A B) 0 0 (spectralMeet A B))
      (fromBlocks A 0 0 B) := by
  have hLHS : (fromBlocks (spectralJoin A B) 0 0 (spectralMeet A B)).IsHermitian :=
    isHermitian_fromBlocks_zero (isHermitian_spectralJoin A B) (isHermitian_spectralMeet A B)
  have hRHS : (fromBlocks A 0 0 B).IsHermitian :=
    isHermitian_fromBlocks_zero hA hB
  refine unitarilyEquiv_of_card_eigenvalues_gt_eq hLHS hRHS fun t ↦ ?_
  rw [← rank_spectralProj hLHS t, ← rank_spectralProj hRHS t,
    rank_spectralProj_fromBlocks (isHermitian_spectralJoin A B) (isHermitian_spectralMeet A B) t,
    rank_spectralProj_fromBlocks hA hB t,
    spectralProj_spectralJoin hA hB t, spectralProj_spectralMeet hA hB t,
    rank_projJoin_add_rank_projMeet]

/-! ### 3. Spectrum Inclusion, Functional Calculus Trace Identity `(2.4)`, and Corollary 2.2 -/

private lemma spectralProj_lt_ne_of_mem_spectrum {X : Matrix n n 𝕜}
    (hX : X.IsHermitian) {μ s : ℝ} (hμ : μ ∈ spectrum ℝ X) (hs : s < μ) :
    spectralProj X s ≠ spectralProj X μ := by
  intro heq
  have hrank : (spectralProj X μ).rank < (spectralProj X s).rank := by
    rw [rank_spectralProj hX μ, rank_spectralProj hX s]
    rw [hX.spectrum_real_eq_range_eigenvalues] at hμ
    rcases hμ with ⟨i₀, rfl⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hs.trans hi
    · intro hsub_eq
      have hi₀ : i₀ ∈ Finset.filter (fun i ↦ s < hX.eigenvalues i) Finset.univ := by simp [hs]
      rw [← hsub_eq] at hi₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
      exact lt_irrefl _ hi₀
  rw [heq] at hrank
  exact lt_irrefl _ hrank

private lemma exists_lt_forall_spectrum_iff {A B : Matrix n n 𝕜} {μ : ℝ}
    (hnot : μ ∉ spectrum ℝ A ∪ spectrum ℝ B) :
    ∃ s < μ, (∀ x ∈ spectrum ℝ A, s < x ↔ μ < x) ∧
      (∀ x ∈ spectrum ℝ B, s < x ↔ μ < x) := by
  classical
  rw [Set.mem_union, not_or] at hnot
  set F := Finset.filter (· < μ)
    (A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset)
  by_cases hne : F.Nonempty
  · set m := F.max' hne
    have hm_lt : m < μ := (Finset.mem_filter.mp (Finset.max'_mem F hne)).2
    refine ⟨(m + μ) / 2, by linarith, fun x hx ↦ ⟨fun h ↦ ?_, fun h ↦ by linarith⟩,
      fun x hx ↦ ⟨fun h ↦ ?_, fun h ↦ by linarith⟩⟩
    · by_contra hle
      have hx_lt : x < μ := lt_of_le_of_ne (not_lt.mp hle) fun hEq ↦ hnot.1 (hEq ▸ hx)
      have hxF : x ∈ F := by simp [F, hx, hx_lt]
      have hxm : x ≤ m := Finset.le_max' F x hxF
      linarith
    · by_contra hle
      have hx_lt : x < μ := lt_of_le_of_ne (not_lt.mp hle) fun hEq ↦ hnot.2 (hEq ▸ hx)
      have hxF : x ∈ F := by simp [F, hx, hx_lt]
      have hxm : x ≤ m := Finset.le_max' F x hxF
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨μ - 1, by linarith, fun x hx ↦ ⟨fun _ ↦ ?_, fun h ↦ by linarith⟩,
      fun x hx ↦ ⟨fun _ ↦ ?_, fun h ↦ by linarith⟩⟩
    · by_contra hle
      have hx_lt : x < μ := lt_of_le_of_ne (not_lt.mp hle) fun hEq ↦ hnot.1 (hEq ▸ hx)
      have hxF : x ∈ F := by simp [F, hx, hx_lt]
      rw [hne] at hxF
      exact Finset.notMem_empty x hxF
    · by_contra hle
      have hx_lt : x < μ := lt_of_le_of_ne (not_lt.mp hle) fun hEq ↦ hnot.2 (hEq ▸ hx)
      have hxF : x ∈ F := by simp [F, hx, hx_lt]
      rw [hne] at hxF
      exact Finset.notMem_empty x hxF

/-- The spectrum of $A \vee B$ lies in $\sigma_{\mathbb{R}}(A) \cup \sigma_{\mathbb{R}}(B)$
(Section 2, line 202). -/
theorem spectrum_spectralJoin_subset {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectrum ℝ (spectralJoin A B) ⊆ spectrum ℝ A ∪ spectrum ℝ B := by
  intro μ hμ
  by_contra hnot
  obtain ⟨s, hsμ, hsA, hsB⟩ := exists_lt_forall_spectrum_iff hnot
  refine spectralProj_lt_ne_of_mem_spectrum (isHermitian_spectralJoin A B) hμ hsμ ?_
  rw [spectralProj_spectralJoin hA hB s, spectralProj_spectralJoin hA hB μ,
    spectralProj_eq_of_forall_iff hsA, spectralProj_eq_of_forall_iff hsB]

/-- The spectrum of $A \wedge B$ lies in $\sigma_{\mathbb{R}}(A) \cup \sigma_{\mathbb{R}}(B)$
(Section 2, line 202). -/
theorem spectrum_spectralMeet_subset {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectrum ℝ (spectralMeet A B) ⊆ spectrum ℝ A ∪ spectrum ℝ B := by
  intro μ hμ
  by_contra hnot
  obtain ⟨s, hsμ, hsA, hsB⟩ := exists_lt_forall_spectrum_iff hnot
  refine spectralProj_lt_ne_of_mem_spectrum (isHermitian_spectralMeet A B) hμ hsμ ?_
  rw [spectralProj_spectralMeet hA hB s, spectralProj_spectralMeet hA hB μ,
    spectralProj_eq_of_forall_iff hsA, spectralProj_eq_of_forall_iff hsB]

/-- Continuous functional calculus commutes with unitary conjugation $U Y U^*$. -/
theorem cfc_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m 𝕜} (hY : Y.IsHermitian) (U : Matrix.unitaryGroup m 𝕜) (f : ℝ → ℝ) :
    cfc f ((U : Matrix m m 𝕜) * Y * star (U : Matrix m m 𝕜)) =
      (U : Matrix m m 𝕜) * cfc f Y * star (U : Matrix m m 𝕜) := by
  classical
  set X := (U : Matrix m m 𝕜) * Y * star (U : Matrix m m 𝕜)
  have hU_mul : (U : Matrix m m 𝕜) * star (U : Matrix m m 𝕜) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hX : X.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, hY.eq, ← mul_assoc]
    rfl
  set s : Finset ℝ := X.finite_real_spectrum.toFinset ∪ Y.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (s := (s : Set ℝ))) ht
  have h1 : cfc f X = Polynomial.aeval X q := by
    rw [← cfc_polynomial q X hX.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have h2 : cfc f Y = Polynomial.aeval Y q := by
    rw [← cfc_polynomial q Y hY.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  rw [h1, h2]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    noncomm_ring
  | monomial k c =>
    have hpow : ∀ j : ℕ,
        X ^ j = (U : Matrix m m 𝕜) * (Y ^ j) * star (U : Matrix m m 𝕜) := by
      intro j
      induction j with
      | zero => simp [hU_mul]
      | succ j ihj =>
        calc X ^ (j + 1)
            = X ^ j * X := pow_succ X j
          _ = ((U : Matrix m m 𝕜) * Y ^ j * star (U : Matrix m m 𝕜)) *
                ((U : Matrix m m 𝕜) * Y * star (U : Matrix m m 𝕜)) := by rw [ihj]
          _ = (U : Matrix m m 𝕜) * Y ^ j *
                (star (U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)) * Y *
                star (U : Matrix m m 𝕜) := by noncomm_ring
          _ = (U : Matrix m m 𝕜) * (Y ^ j * Y) * star (U : Matrix m m 𝕜) := by
                rw [Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.mul_one]
                noncomm_ring
          _ = (U : Matrix m m 𝕜) * Y ^ (j + 1) * star (U : Matrix m m 𝕜) := by
                rw [← pow_succ]
    have halg : ∀ Z : Matrix m m 𝕜,
        (algebraMap ℝ (Matrix m m 𝕜)) c * Z = (c : 𝕜) • Z := fun Z ↦ by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X_pow,
      halg, halg, hpow k, Matrix.mul_smul, Matrix.smul_mul]

/-- Unitary equivalence of Hermitian matrices is preserved by continuous functional calculus
$X \simeq Y \implies f(X) \simeq f(Y)$. -/
theorem UnitarilyEquiv.cfc {m : Type*} [Fintype m] [DecidableEq m]
    {X Y : Matrix m m 𝕜} (hY : Y.IsHermitian) (h : UnitarilyEquiv X Y) (f : ℝ → ℝ) :
    UnitarilyEquiv (cfc f X) (cfc f Y) := by
  rcases (unitarilyEquiv_iff X Y).mp h with ⟨U, rfl⟩
  exact (unitarilyEquiv_iff _ _).mpr ⟨U, cfc_unitary_conj hY U f⟩

/-- Applying any function $f : \mathbb{R} \to \mathbb{R}$ to `(2.3)` gives
$f(A \vee B) \oplus f(A \wedge B) \simeq f(A) \oplus f(B)$
(Section 2, unnumbered display between Theorem 2.1 and `(2.4)`). -/
theorem unitarilyEquiv_fromBlocks_cfc_spectralJoin_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    UnitarilyEquiv
      (fromBlocks (cfc f (spectralJoin A B)) 0 0 (cfc f (spectralMeet A B)))
      (fromBlocks (cfc f A) 0 0 (cfc f B)) := by
  rw [← cfc_fromBlocks (isHermitian_spectralJoin A B) (isHermitian_spectralMeet A B) f,
    ← cfc_fromBlocks hA hB f]
  exact (unitarilyEquiv_fromBlocks_spectralJoin_spectralMeet hA hB).cfc
    (isHermitian_fromBlocks_zero hA hB) f

/-- **Functional calculus trace identity** (Section 2, equation `(2.4)`):
For every $A, B \in \mathbb{M}_n^{\mathrm{h}}$ and $f : \mathbb{R} \to \mathbb{R}$,
$\mathrm{Tr}\,f(A \vee B) + \mathrm{Tr}\,f(A \wedge B) = \mathrm{Tr}\,f(A) + \mathrm{Tr}\,f(B)$. -/
theorem trace_cfc_spectralJoin_add_trace_cfc_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    (cfc f (spectralJoin A B)).trace + (cfc f (spectralMeet A B)).trace =
      (cfc f A).trace + (cfc f B).trace := by
  have htr := (unitarilyEquiv_fromBlocks_cfc_spectralJoin_spectralMeet hA hB f).trace_eq
  simpa only [trace_fromBlocks_eq] using htr

/-- Scalar-valued ($\mathbb{K}$-valued, e.g., complex-valued when $\mathbb{K} = \mathbb{C}$)
functional calculus on a Hermitian matrix $X \in \mathbb{M}_m(\mathbb{K})$:
$f(X) = (\mathrm{Re} \circ f)(X) + i\,(\mathrm{Im} \circ f)(X)$. -/
def scalarCfc {m : Type*} [Fintype m] [DecidableEq m]
    (f : ℝ → 𝕜) (X : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  cfc (fun t ↦ RCLike.re (f t)) X + (RCLike.I : 𝕜) • cfc (fun t ↦ RCLike.im (f t)) X

theorem scalarCfc_def {m : Type*} [Fintype m] [DecidableEq m]
    (f : ℝ → 𝕜) (X : Matrix m m 𝕜) :
    scalarCfc f X =
      cfc (fun t ↦ RCLike.re (f t)) X + (RCLike.I : 𝕜) • cfc (fun t ↦ RCLike.im (f t)) X := by
  rfl

/-- Trace formula for the scalar-valued functional calculus on a Hermitian matrix
$X \in \mathbb{M}_m(\mathbb{K})$: $\mathrm{Tr}\,f(X) = \sum_{i} f(\lambda_i(X))$. -/
theorem trace_scalarCfc {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m 𝕜} (hX : X.IsHermitian) (f : ℝ → 𝕜) :
    (scalarCfc f X).trace = ∑ i : m, f (hX.eigenvalues i) := by
  rw [scalarCfc_def, Matrix.trace_add, Matrix.trace_smul,
    hX.trace_cfc (fun t ↦ RCLike.re (f t)), hX.trace_cfc (fun t ↦ RCLike.im (f t)),
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]

theorem scalarCfc_fromBlocks {X Y : Matrix n n 𝕜}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (f : ℝ → 𝕜) :
    scalarCfc f (fromBlocks X 0 0 Y) = fromBlocks (scalarCfc f X) 0 0 (scalarCfc f Y) := by
  simp [scalarCfc_def, cfc_fromBlocks hX hY, fromBlocks_smul, fromBlocks_add]

theorem UnitarilyEquiv.scalarCfc {m : Type*} [Fintype m] [DecidableEq m]
    {X Y : Matrix m m 𝕜} (hY : Y.IsHermitian) (h : UnitarilyEquiv X Y) (f : ℝ → 𝕜) :
    UnitarilyEquiv (scalarCfc f X) (scalarCfc f Y) := by
  rcases (unitarilyEquiv_iff X Y).mp h with ⟨U, rfl⟩
  refine (unitarilyEquiv_iff _ _).mpr ⟨U, ?_⟩
  rw [← Matrix.star_eq_conjTranspose, scalarCfc_def, scalarCfc_def,
    cfc_unitary_conj hY U, cfc_unitary_conj hY U,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Unitary equivalence $f(A \vee B) \oplus f(A \wedge B) \simeq f(A) \oplus f(B)$ for any
scalar-valued ($\mathbb{K}$-valued) function $f : \mathbb{R} \to \mathbb{K}$
(Section 2, line 206). -/
theorem unitarilyEquiv_fromBlocks_scalarCfc_spectralJoin_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → 𝕜) :
    UnitarilyEquiv
      (fromBlocks (scalarCfc f (spectralJoin A B)) 0 0 (scalarCfc f (spectralMeet A B)))
      (fromBlocks (scalarCfc f A) 0 0 (scalarCfc f B)) := by
  rw [← scalarCfc_fromBlocks (isHermitian_spectralJoin A B) (isHermitian_spectralMeet A B) f,
    ← scalarCfc_fromBlocks hA hB f]
  exact (unitarilyEquiv_fromBlocks_spectralJoin_spectralMeet hA hB).scalarCfc
    (isHermitian_fromBlocks_zero hA hB) f

/-- **Scalar-valued functional calculus trace identity** (Section 2, equation `(2.4)`):
For every $A, B \in \mathbb{M}_n^{\mathrm{h}}$ and $f : \mathbb{R} \to \mathbb{K}$,
$\mathrm{Tr}\,f(A \vee B) + \mathrm{Tr}\,f(A \wedge B) = \mathrm{Tr}\,f(A) + \mathrm{Tr}\,f(B)$. -/
theorem trace_scalarCfc_spectralJoin_add_trace_scalarCfc_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → 𝕜) :
    (scalarCfc f (spectralJoin A B)).trace + (scalarCfc f (spectralMeet A B)).trace =
      (scalarCfc f A).trace + (scalarCfc f B).trace := by
  have htr := (unitarilyEquiv_fromBlocks_scalarCfc_spectralJoin_spectralMeet hA hB f).trace_eq
  simpa only [trace_fromBlocks_eq] using htr

/-- **Trace identity for the spectral join and meet of Hermitian matrices**
(Section 2, equation `(2.5)`):
For every $A, B \in \mathbb{M}_n^{\mathrm{h}}$,
$\mathrm{Tr}(A \vee B) + \mathrm{Tr}(A \wedge B) = \mathrm{Tr}\,A + \mathrm{Tr}\,B$. -/
theorem trace_spectralJoin_add_trace_spectralMeet {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (spectralJoin A B).trace + (spectralMeet A B).trace = A.trace + B.trace := by
  have h := trace_cfc_spectralJoin_add_trace_cfc_spectralMeet hA hB id
  rwa [cfc_id ℝ (spectralJoin A B) (isHermitian_spectralJoin A B).isSelfAdjoint,
    cfc_id ℝ (spectralMeet A B) (isHermitian_spectralMeet A B).isSelfAdjoint,
    cfc_id ℝ A hA.isSelfAdjoint,
    cfc_id ℝ B hB.isSelfAdjoint] at h

/-- **Corollary 2.2, equation `(2.5)`**:
For $A, B \in \mathbb{M}_n^+$ (and more generally $A, B \in \mathbb{M}_n^{\mathrm{h}}$),
$\mathrm{Tr}(A + B) - \mathrm{Tr}(A \vee B) = \mathrm{Tr}(A \wedge B)$. -/
theorem trace_add_sub_trace_spectralJoin {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).trace - (spectralJoin A B).trace = (spectralMeet A B).trace := by
  rw [Matrix.trace_add, ← trace_spectralJoin_add_trace_spectralMeet hA hB, add_sub_cancel_left]

/-- **Corollary 2.2, first equivalence**:
For $A, B \in \mathbb{M}_n^+$,
$\mathrm{Tr}(A \vee B) = \mathrm{Tr}(A + B) \iff A \wedge B = 0$. -/
theorem trace_spectralJoin_eq_trace_add_iff_spectralMeet_eq_zero {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (spectralJoin A B).trace = (A + B).trace ↔ spectralMeet A B = 0 := by
  rw [eq_comm (a := (spectralJoin A B).trace), ← sub_eq_zero,
    trace_add_sub_trace_spectralJoin hA.isHermitian hB.isHermitian,
    trace_eq_zero_iff_of_posSemidef (posSemidef_spectralMeet hA hB)]

/-- **Corollary 2.2, second equivalence**:
For $A, B \in \mathbb{M}_n^+$,
$A \wedge B = 0 \iff \mathrm{Ran}\,A \cap \mathrm{Ran}\,B = \bot$,
and therefore $\mathrm{Tr}(A \vee B) = \mathrm{Tr}(A + B) \iff
\mathrm{Ran}\,A \cap \mathrm{Ran}\,B = \bot$. -/
theorem spectralMeet_eq_zero_iff_matRange_inf_eq_bot {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    spectralMeet A B = 0 ↔ matRange A ⊓ matRange B = ⊥ := by
  rw [← matRange_eq_bot_iff, matRange_spectralMeet hA hB]

theorem trace_spectralJoin_eq_trace_add_iff_matRange_inf_eq_bot {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (spectralJoin A B).trace = (A + B).trace ↔ matRange A ⊓ matRange B = ⊥ :=
  (trace_spectralJoin_eq_trace_add_iff_spectralMeet_eq_zero hA hB).trans
    (spectralMeet_eq_zero_iff_matRange_inf_eq_bot hA hB)

end TwoMatrices

end Papers.arxiv_2609_39659

end

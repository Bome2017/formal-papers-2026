module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Papers.arxiv_2609_23004.Basic
public import Papers.arxiv_2609_23004.Operators
import Mathlib.Logic.Encodable.Basic

/-!
# Quantitative Expansion from Quasi-Locality

This module formalizes Section 4.1 (Quantitative expansion from quasi-locality) of Jiawen Zhang and
Jingming Zhu, *Quantitative decomposition and approximation for quasi-local operators*
(`arXiv:2609.23004`), proved under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2609_23004.muPt`, `Papers.arxiv_2609_23004.muSet`:
  the point weight $\mu(x) = |u(x)|^2$ and subset weight $\mu(A) = \|\chi_A u\|^2$ associated with
  a vector $u \in \ell^2(X; \mathbb{C})$.
* `Papers.arxiv_2609_23004.muSet_rBoundary_gt_half`: Lemma 4.1 (`lem:app MAE 1`).
* `Papers.arxiv_2609_23004.muSet_rBoundary_gt_div_28`: Lemma 4.2 (`lem:app MAE 2`).
* `Papers.arxiv_2609_23004.muSet_relBoundary_gt_half`: Lemma 4.3 (`lem:app MAE 3 domain`).
* `Papers.arxiv_2609_23004.SymmetricPartialTranslationCover` and
  `Papers.arxiv_2609_23004.exists_symmetricPartialTranslationCover`: symmetric partial
  translation covers of $\{(x, y) : d(x, y) \le r\}$ of size $4 N_X(r)$ (Equation (4.1)).
* `Papers.arxiv_2609_23004.exists_expansion_domain`: Lemma 4.4 (`lem:app domain of expansion`),
  producing an expansion domain $Y \subseteq X$ with controlled weight ratios via Zorn's lemma.
-/

public section

open scoped ENNReal lp

namespace Papers.arxiv_2609_23004

universe u

/-! ## Point and Subset Weights $\mu(x) = |u(x)|^2$ and $\mu(A) = \|\chi_A u\|^2$ -/

section WeightMeasure

variable {X : Type u}

/-- The point weight $\mu(x) := |u(x)|^2$ associated with $u \in \ell^2(X; \mathbb{C})$
(`Quantitative_decomposition.tex`, line 617). -/
noncomputable def muPt (u : Ell2 X ℂ) (x : X) : ℝ :=
  ‖u x‖ ^ 2

lemma muPt_def (u : Ell2 X ℂ) (x : X) : muPt u x = ‖u x‖ ^ 2 := by rfl

theorem muPt_nonneg (u : Ell2 X ℂ) (x : X) : 0 ≤ muPt u x :=
  sq_nonneg _

theorem muPt_pos_iff (u : Ell2 X ℂ) (x : X) : 0 < muPt u x ↔ u x ≠ 0 := by
  rw [muPt_def, sq_pos_iff, norm_ne_zero_iff]

theorem summable_muPt (u : Ell2 X ℂ) : Summable (muPt u) := by
  have h := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hr : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [hr] at h
  have heq : muPt u = fun x : X ↦ ‖u x‖ ^ 2 := funext fun x ↦ muPt_def u x
  rw [heq]
  simpa only [Real.rpow_two] using h

theorem tsum_muPt (u : Ell2 X ℂ) : ∑' x : X, muPt u x = ‖u‖ ^ 2 := by
  simpa only [muPt_def] using (ell2_norm_sq_eq_tsum u).symm

/-- A vector $u \in \ell^2(X; \mathbb{C})$ with full support forces the index set $X$ to be
countable (`Quantitative_decomposition.tex`, line 617). -/
theorem countable_of_fullSupport {u : Ell2 X ℂ} (hsupp : ∀ x : X, u x ≠ 0) : Countable X := by
  have hcnt : (Function.support (muPt u)).Countable := (summable_muPt u).countable_support
  have huniv : Function.support (muPt u) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
    exact ((muPt_pos_iff u x).mpr (hsupp x)).ne'
  rw [huniv] at hcnt
  exact Set.countable_univ_iff.mp hcnt

/-- The subset weight $\mu(A) := \|\chi_A u\|^2$ associated with $u \in \ell^2(X; \mathbb{C})$
(`Quantitative_decomposition.tex`, line 617). -/
noncomputable def muSet (u : Ell2 X ℂ) (A : Set X) : ℝ :=
  ‖indicatorProj A u‖ ^ 2

lemma muSet_def (u : Ell2 X ℂ) (A : Set X) : muSet u A = ‖indicatorProj A u‖ ^ 2 := by rfl

theorem muSet_eq_tsum (u : Ell2 X ℂ) (A : Set X) [∀ x, Decidable (x ∈ A)] :
    muSet u A = ∑' x : X, if x ∈ A then muPt u x else 0 := by
  simpa only [muSet_def, muPt_def] using norm_indicatorProj_sq_eq_tsum A u

theorem muSet_eq_tsum_subtype (u : Ell2 X ℂ) (A : Set X) :
    muSet u A = ∑' x : A, muPt u x.1 := by
  classical
  rw [muSet_eq_tsum u A, tsum_subtype A (muPt u)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx]

theorem summable_muPt_subtype (u : Ell2 X ℂ) (A : Set X) :
    Summable fun x : A ↦ muPt u x.1 :=
  (summable_muPt u).subtype (· ∈ A)

theorem muSet_nonneg (u : Ell2 X ℂ) (A : Set X) : 0 ≤ muSet u A :=
  sq_nonneg _

@[simp]
theorem muSet_empty (u : Ell2 X ℂ) : muSet u ∅ = 0 := by
  simp [muSet_def]

@[simp]
theorem muSet_univ (u : Ell2 X ℂ) : muSet u Set.univ = ‖u‖ ^ 2 := by
  simp [muSet_def]

theorem muSet_univ_of_norm_eq_one {u : Ell2 X ℂ} (hu : ‖u‖ = 1) : muSet u Set.univ = 1 := by
  rw [muSet_univ, hu, one_pow]

theorem muSet_mono (u : Ell2 X ℂ) {A B : Set X} (hAB : A ⊆ B) : muSet u A ≤ muSet u B := by
  rw [muSet_def, muSet_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicatorProj_mono hAB u) 2

theorem muSet_le_norm_sq (u : Ell2 X ℂ) (A : Set X) : muSet u A ≤ ‖u‖ ^ 2 := by
  simpa only [muSet_univ] using muSet_mono u (Set.subset_univ A)

theorem muSet_le_one {u : Ell2 X ℂ} (hu : ‖u‖ = 1) (A : Set X) : muSet u A ≤ 1 := by
  simpa [hu] using muSet_le_norm_sq u A

theorem muSet_union_of_disjoint (u : Ell2 X ℂ) {A B : Set X} (hAB : Disjoint A B) :
    muSet u (A ∪ B) = muSet u A + muSet u B :=
  norm_indicatorProj_sq_add_of_disjoint hAB u

theorem muSet_add_compl (u : Ell2 X ℂ) (A : Set X) :
    muSet u A + muSet u Aᶜ = ‖u‖ ^ 2 :=
  norm_indicatorProj_sq_add_compl A u

theorem muSet_compl_of_norm_eq_one {u : Ell2 X ℂ} (hu : ‖u‖ = 1) (A : Set X) :
    muSet u Aᶜ = 1 - muSet u A := by
  have h := muSet_add_compl u A
  rw [hu, one_pow] at h
  linarith

theorem muSet_sdiff (u : Ell2 X ℂ) {A B : Set X} (hBA : B ⊆ A) :
    muSet u (A \ B) = muSet u A - muSet u B := by
  have hdisj : Disjoint (A \ B) B := disjoint_sdiff_self_left
  have hunion : (A \ B) ∪ B = A := Set.sdiff_union_of_subset hBA
  have h := muSet_union_of_disjoint u hdisj
  rw [hunion] at h
  linarith

theorem muSet_sdiff_ge (u : Ell2 X ℂ) (A B : Set X) :
    muSet u A - muSet u B ≤ muSet u (A \ B) := by
  have hdisj : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hunion : (A \ B) ∪ (A ∩ B) = A := Set.sdiff_union_inter A B
  have h := muSet_union_of_disjoint u hdisj
  rw [hunion] at h
  have hle : muSet u (A ∩ B) ≤ muSet u B := muSet_mono u Set.inter_subset_right
  linarith

theorem muSet_union_le (u : Ell2 X ℂ) (A B : Set X) :
    muSet u (A ∪ B) ≤ muSet u A + muSet u B := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hunion : A ∪ (B \ A) = A ∪ B := Set.union_sdiff_self
  have h := muSet_union_of_disjoint u hdisj
  rw [hunion] at h
  have hle : muSet u (B \ A) ≤ muSet u B := muSet_mono u Set.sdiff_subset
  linarith

theorem muSet_biUnion_finset_le {ι : Type*} (u : Ell2 X ℂ) (s : Finset ι) (A : ι → Set X) :
    muSet u (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, muSet u (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (muSet_union_le u (A i) (⋃ j ∈ s, A j)).trans (add_le_add le_rfl ih)

theorem muSet_iUnion_fin_le (u : Ell2 X ℂ) {N : ℕ} (A : Fin N → Set X) :
    muSet u (⋃ i : Fin N, A i) ≤ ∑ i : Fin N, muSet u (A i) := by
  have h := muSet_biUnion_finset_le u (Finset.univ : Finset (Fin N)) A
  simpa only [Finset.mem_univ, Set.iUnion_true] using h

@[simp]
theorem muSet_singleton (u : Ell2 X ℂ) (x : X) : muSet u {x} = muPt u x := by
  classical
  rw [muSet_eq_tsum u {x}, tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

theorem muSet_finset_eq_sum (u : Ell2 X ℂ) (s : Finset X) :
    muSet u (s : Set X) = ∑ x ∈ s, muPt u x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.coe_insert, Finset.sum_insert hx]
    have hdisj : Disjoint ({x} : Set X) (s : Set X) := by
      rw [Set.disjoint_singleton_left]
      exact hx
    rw [Set.insert_eq, muSet_union_of_disjoint u hdisj, muSet_singleton, ih]

theorem muSet_pos_iff_nonempty {u : Ell2 X ℂ} (hsupp : ∀ x : X, u x ≠ 0) (A : Set X) :
    0 < muSet u A ↔ A.Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, muSet_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨x, hx⟩
    have hpt : 0 < muPt u x := (muPt_pos_iff u x).mpr (hsupp x)
    have hle : muSet u {x} ≤ muSet u A := muSet_mono u (Set.singleton_subset_iff.mpr hx)
    rw [muSet_singleton] at hle
    exact hpt.trans_le hle

private theorem muSet_le_of_finset_le (u : Ell2 X ℂ) {A : Set X} {M : ℝ}
    (hbound : ∀ s : Finset X, (s : Set X) ⊆ A → muSet u (s : Set X) ≤ M) :
    muSet u A ≤ M := by
  classical
  rw [muSet_eq_tsum u A]
  have hsumm : Summable (fun x : X ↦ if x ∈ A then muPt u x else 0) := by
    refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) (summable_muPt u)
    · split_ifs
      · exact muPt_nonneg u x
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact muPt_nonneg u x
  refine le_of_tendsto hsumm.hasSum (Filter.Eventually.of_forall fun s ↦ ?_)
  have hfilt : (∑ x ∈ s, if x ∈ A then muPt u x else 0) =
      ∑ x ∈ s.filter (· ∈ A), muPt u x := by
    rw [Finset.sum_filter]
  rw [hfilt, ← muSet_finset_eq_sum u (s.filter (· ∈ A))]
  refine hbound (s.filter (· ∈ A)) ?_
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter] at hx
  exact hx.2

/-- Key quasi-locality estimate on separated sets: if $u$ is a unit vector and $P_u$ is
$(\varepsilon, R)$-quasi-local, then $\mu(A) \mu(B) < \varepsilon^2$ whenever $d(A, B) > R$
(`Quantitative_decomposition.tex`, line 635). -/
theorem muSet_mul_muSet_lt_of_isQuasiLocalAt [PseudoMetricSpace X] {ε R : ℝ}
    {u : Ell2 X ℂ} (hu : ‖u‖ = 1) (hql : IsQuasiLocalAt ε R (rankOneProj u))
    {A B : Set X} (hAB : SetSeparatedGt R A B) :
    muSet u A * muSet u B < ε ^ 2 := by
  have h := (isQuasiLocalAt_iff ε R (rankOneProj u)).mp hql A B hAB
  rw [norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu A B] at h
  have hnn : 0 ≤ ‖indicatorProj A u‖ * ‖indicatorProj B u‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq : (‖indicatorProj A u‖ * ‖indicatorProj B u‖) ^ 2 < ε ^ 2 :=
    pow_lt_pow_left₀ h hnn two_ne_zero
  simpa only [muSet_def, mul_pow] using hsq

end WeightMeasure

/-! ## Quantitative Boundary Expansion (Lemmas 4.1, 4.2, and 4.3) -/

section BoundaryExpansion

variable {X : Type u} [PseudoMetricSpace X]

/-- **Lemma 4.1** (`lem:app MAE 1`, `Quantitative_decomposition.tex`, lines 628–638):
For any $A \subseteq X$ with $4 \varepsilon^2 \le \mu(A) \le \frac{1}{2}$,
we have $\mu(\partial_R(A)) > \frac{1}{2} \mu(A)$. -/
theorem muSet_rBoundary_gt_half {ε R : ℝ} {u : Ell2 X ℂ}
    (hu : ‖u‖ = 1) (hql : IsQuasiLocalAt ε R (rankOneProj u))
    (hε : ε ∈ Set.Ioo 0 (1 / 10)) (hR : 0 < R)
    {A : Set X} (hA₁ : 4 * ε ^ 2 ≤ muSet u A) (hA₂ : muSet u A ≤ 1 / 2) :
    (1 / 2 : ℝ) * muSet u A < muSet u (rBoundary R A) := by
  have hsep : SetSeparatedGt R A (rNeighbourhood R A)ᶜ :=
    setSeparatedGt_compl_rNeighbourhood R A
  have hmul : muSet u A * muSet u (rNeighbourhood R A)ᶜ < ε ^ 2 :=
    muSet_mul_muSet_lt_of_isQuasiLocalAt hu hql hsep
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hcompl_lt : muSet u (rNeighbourhood R A)ᶜ < 1 / 4 := by
    have hnn : 0 ≤ muSet u (rNeighbourhood R A)ᶜ := muSet_nonneg u _
    nlinarith
  have hnbhd : 3 / 4 < muSet u (rNeighbourhood R A) := by
    have hadd := muSet_add_compl u (rNeighbourhood R A)
    rw [hu, one_pow] at hadd
    linarith
  have hsplit : muSet u (rNeighbourhood R A) = muSet u A + muSet u (rBoundary R A) := by
    rw [← union_rBoundary_eq_rNeighbourhood hR.le A,
      muSet_union_of_disjoint u (disjoint_self_rBoundary R A)]
  linarith

/-- **Lemma 4.2** (`lem:app MAE 2`, `Quantitative_decomposition.tex`, lines 642–650):
For any $A \subseteq X$ with $4 \varepsilon^2 \le \mu(A) \le \frac{7}{8}$,
we have $\mu(\partial_R(A)) > \frac{1}{28} \mu(A)$. -/
theorem muSet_rBoundary_gt_div_28 {ε R : ℝ} {u : Ell2 X ℂ}
    (hu : ‖u‖ = 1) (hql : IsQuasiLocalAt ε R (rankOneProj u))
    (hε : ε ∈ Set.Ioo 0 (1 / 10)) (hR : 0 < R)
    {A : Set X} (hA₁ : 4 * ε ^ 2 ≤ muSet u A) (hA₂ : muSet u A ≤ 7 / 8) :
    (1 / 28 : ℝ) * muSet u A < muSet u (rBoundary R A) := by
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hApos : 0 < muSet u A := by linarith
  by_cases hhalf : muSet u A ≤ 1 / 2
  · have h := muSet_rBoundary_gt_half hu hql hε hR hA₁ hhalf
    linarith
  · push Not at hhalf
    set B : Set X := (rNeighbourhood R A)ᶜ
    have hBAc : B ⊆ Aᶜ := Set.compl_subset_compl.mpr (self_subset_rNeighbourhood hR.le A)
    have hB_le : muSet u B ≤ 1 / 2 := by
      have h1 : muSet u B ≤ muSet u Aᶜ := muSet_mono u hBAc
      rw [muSet_compl_of_norm_eq_one hu A] at h1
      linarith
    by_cases hBsmall : muSet u B < 1 / 16
    · have hnbhd : 15 / 16 < muSet u (rNeighbourhood R A) := by
        have hadd := muSet_add_compl u (rNeighbourhood R A)
        rw [hu, one_pow] at hadd
        change muSet u (rNeighbourhood R A) + muSet u B = 1 at hadd
        linarith
      have hsplit : muSet u (rNeighbourhood R A) = muSet u A + muSet u (rBoundary R A) := by
        rw [← union_rBoundary_eq_rNeighbourhood hR.le A,
          muSet_union_of_disjoint u (disjoint_self_rBoundary R A)]
      linarith
    · push Not at hBsmall
      have hB_ge : 4 * ε ^ 2 ≤ muSet u B := by
        have h1 : ε < 1 / 10 := hε.2
        have h2 : 0 < ε := hε.1
        nlinarith
      have hBexp : (1 / 2 : ℝ) * muSet u B < muSet u (rBoundary R B) :=
        muSet_rBoundary_gt_half hu hql hε hR hB_ge hB_le
      have hsub : rBoundary R B ⊆ rBoundary R A := rBoundary_compl_rNeighbourhood_subset R A
      have hmono : muSet u (rBoundary R B) ≤ muSet u (rBoundary R A) := muSet_mono u hsub
      linarith

/-- **Lemma 4.3** (`lem:app MAE 3 domain`, `Quantitative_decomposition.tex`, lines 652–672):
For $L \in \mathbb{N}$ with $(1 + \frac{1}{28})^L \ge \frac{1}{4 \varepsilon^2}$, any
$Y \subseteq X$ with $\mu(Y) \ge \frac{1}{2}$, and any $A \subseteq Y$ with
$8 \varepsilon^2 \mu(Y) \le \mu(A) \le \frac{1}{2} \mu(Y)$, we have
$\mu(\partial^Y_{LR}(A)) > \frac{1}{2} \mu(A)$. -/
theorem muSet_relBoundary_gt_half {ε R : ℝ} {u : Ell2 X ℂ}
    (hu : ‖u‖ = 1) (hql : IsQuasiLocalAt ε R (rankOneProj u))
    (hε : ε ∈ Set.Ioo 0 (1 / 10)) (hR : 0 < R)
    {L : ℕ} (hL : 1 / (4 * ε ^ 2) ≤ (1 + 1 / 28 : ℝ) ^ L)
    {Y A : Set X} (hY : 1 / 2 ≤ muSet u Y) (hAY : A ⊆ Y)
    (hA₁ : 8 * ε ^ 2 * muSet u Y ≤ muSet u A) (hA₂ : muSet u A ≤ (1 / 2) * muSet u Y) :
    (1 / 2 : ℝ) * muSet u A < muSet u (relBoundary Y ((L : ℝ) * R) A) := by
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  have hA_ge : 4 * ε ^ 2 ≤ muSet u A := by nlinarith
  have hnbhd_gt : 1 - (1 / 4) * muSet u Y < muSet u (rNeighbourhood ((L : ℝ) * R) A) := by
    by_contra hle
    push Not at hle
    have hNL_le : muSet u (rNeighbourhood ((L : ℝ) * R) A) ≤ 7 / 8 := by linarith
    have hind : ∀ i : ℕ, i ≤ L →
        (1 + 1 / 28 : ℝ) ^ i * muSet u A ≤ muSet u (rNeighbourhood ((i : ℝ) * R) A) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul]
        exact muSet_mono u (self_subset_rNeighbourhood le_rfl A)
      | succ i ih =>
        intro hi
        have hiL : i ≤ L := Nat.le_of_succ_le hi
        have hih := ih hiL
        set Ni : Set X := rNeighbourhood ((i : ℝ) * R) A
        have hiR_nn : 0 ≤ (i : ℝ) * R := mul_nonneg (Nat.cast_nonneg i) hR.le
        have hANi : A ⊆ Ni := self_subset_rNeighbourhood hiR_nn A
        have hNiNL : Ni ⊆ rNeighbourhood ((L : ℝ) * R) A :=
          rNeighbourhood_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hiL) hR.le)
            Set.Subset.rfl
        have hNi₁ : 4 * ε ^ 2 ≤ muSet u Ni := hA_ge.trans (muSet_mono u hANi)
        have hNi₂ : muSet u Ni ≤ 7 / 8 := (muSet_mono u hNiNL).trans hNL_le
        have hexp := muSet_rBoundary_gt_div_28 hu hql hε hR hNi₁ hNi₂
        have hsplit : muSet u (rNeighbourhood R Ni) = muSet u Ni + muSet u (rBoundary R Ni) := by
          rw [← union_rBoundary_eq_rNeighbourhood hR.le Ni,
            muSet_union_of_disjoint u (disjoint_self_rBoundary R Ni)]
        have hsub : rNeighbourhood R Ni ⊆ rNeighbourhood (((i + 1 : ℕ) : ℝ) * R) A := by
          have heq : R + (i : ℝ) * R = ((i + 1 : ℕ) : ℝ) * R := by push_cast; ring
          rw [← heq]
          exact rNeighbourhood_rNeighbourhood_subset R ((i : ℝ) * R) A
        have hstep : (1 + 1 / 28 : ℝ) * muSet u Ni ≤
            muSet u (rNeighbourhood (((i + 1 : ℕ) : ℝ) * R) A) := by
          have h1 : (1 + 1 / 28 : ℝ) * muSet u Ni < muSet u (rNeighbourhood R Ni) := by linarith
          exact h1.le.trans (muSet_mono u hsub)
        calc
          (1 + 1 / 28 : ℝ) ^ (i + 1) * muSet u A
              = (1 + 1 / 28 : ℝ) * ((1 + 1 / 28 : ℝ) ^ i * muSet u A) := by ring
          _ ≤ (1 + 1 / 28 : ℝ) * muSet u Ni :=
            mul_le_mul_of_nonneg_left hih (by norm_num)
          _ ≤ muSet u (rNeighbourhood (((i + 1 : ℕ) : ℝ) * R) A) := hstep
    have hL_bound := hind L le_rfl
    have h1 : (1 : ℝ) ≤ (1 + 1 / 28 : ℝ) ^ L * (4 * ε ^ 2) := by
      have hpos : 0 < 4 * ε ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hL hpos.le
      rwa [one_div_mul_cancel hpos.ne'] at hmul
    have h2 : (1 + 1 / 28 : ℝ) ^ L * (4 * ε ^ 2) ≤ (1 + 1 / 28 : ℝ) ^ L * muSet u A :=
      mul_le_mul_of_nonneg_left hA_ge (pow_nonneg (by norm_num) L)
    linarith
  have hcov : rNeighbourhood ((L : ℝ) * R) A ⊆ (rNeighbourhood ((L : ℝ) * R) A ∩ Y) ∪ Yᶜ := by
    intro x hx
    by_cases hxY : x ∈ Y
    · exact Or.inl ⟨hx, hxY⟩
    · exact Or.inr hxY
  have hle_sum : muSet u (rNeighbourhood ((L : ℝ) * R) A) ≤
      muSet u (rNeighbourhood ((L : ℝ) * R) A ∩ Y) + muSet u Yᶜ :=
    (muSet_mono u hcov).trans (muSet_union_le u _ _)
  rw [muSet_compl_of_norm_eq_one hu Y] at hle_sum
  have hinter_gt : (3 / 4 : ℝ) * muSet u Y < muSet u (rNeighbourhood ((L : ℝ) * R) A ∩ Y) := by
    linarith
  have hLR_nn : 0 ≤ (L : ℝ) * R := mul_nonneg (Nat.cast_nonneg L) hR.le
  have hunion : A ∪ relBoundary Y ((L : ℝ) * R) A = rNeighbourhood ((L : ℝ) * R) A ∩ Y := by
    ext x
    simp only [Set.mem_union, mem_relBoundary_iff, Set.mem_inter_iff, mem_rNeighbourhood_iff]
    constructor
    · rintro (hxA | ⟨hxN, _, hxY⟩)
      · exact ⟨mem_rNeighbourhood_iff.mp (self_subset_rNeighbourhood hLR_nn A hxA), hAY hxA⟩
      · exact ⟨hxN, hxY⟩
    · rintro ⟨hxN, hxY⟩
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hxN, hxA, hxY⟩
  have hdisj : Disjoint A (relBoundary Y ((L : ℝ) * R) A) := by
    rw [Set.disjoint_left]
    intro x hxA hxrel
    exact (mem_relBoundary_iff.mp hxrel).2.1 hxA
  have hsplit : muSet u (rNeighbourhood ((L : ℝ) * R) A ∩ Y) =
      muSet u A + muSet u (relBoundary Y ((L : ℝ) * R) A) := by
    rw [← hunion, muSet_union_of_disjoint u hdisj]
  linarith

end BoundaryExpansion

/-! ## Symmetric Partial Translation Cover (Equation (4.1)) -/

section PartialTranslationCover

/-- A symmetric cover of $\{(x, y) \in X \times X : d(x, y) \le r\}$ by $N$ partial translations
$K_i$ paired by an involution $\mathrm{inv}$ satisfying $K_{\mathrm{inv}(i)} = K_i^{-1}$
(`Quantitative_decomposition.tex`, Equation (4.1), lines 677–681). -/
structure SymmetricPartialTranslationCover (X : Type u) [PseudoMetricSpace X]
    (r : ℝ) (N : ℕ) where
  /-- The family of partial translations $K_i \subseteq X \times X$. -/
  K : Fin N → Set (X × X)
  /-- Involution pairing each $K_i$ with its inverse $K_i^{-1}$. -/
  inv : Fin N → Fin N
  /-- `inv` is an involution. -/
  inv_inv : ∀ i : Fin N, inv (inv i) = i
  /-- Symmetry condition $K_{\mathrm{inv}(i)} = K_i^{-1}$. -/
  K_inv : ∀ i : Fin N, K (inv i) = relInv (K i)
  /-- Each $K_i$ is a partial translation of range at most $r$. -/
  isPartialTranslation : ∀ i : Fin N, IsPartialTranslationWithin r (K i)
  /-- The union of the $K_i$ equals the $r$-entourage $\{(x, y) : d(x, y) \le r\}$. -/
  cover : (⋃ i : Fin N, K i) = {p : X × X | dist p.1 p.2 ≤ r}

namespace SymmetricPartialTranslationCover

variable {X : Type u} [PseudoMetricSpace X] {r : ℝ} {N : ℕ}
variable (c : SymmetricPartialTranslationCover X r N)

/-- The domain $D_i := \{x \in X : \exists y, (x, y) \in K_i\}$ of the partial translation $K_i$
(`Quantitative_decomposition.tex`, line 681). -/
def dom (i : Fin N) : Set X :=
  {x : X | ∃ y : X, (x, y) ∈ c.K i}

lemma dom_def (i : Fin N) : c.dom i = {x : X | ∃ y : X, (x, y) ∈ c.K i} := by rfl

@[simp]
theorem mem_dom_iff {i : Fin N} {x : X} : x ∈ c.dom i ↔ ∃ y : X, (x, y) ∈ c.K i := by rfl

/-- The bijection $\tau_i : D_i \to R_i$ whose graph coincides with $K_i$, extended by the
identity outside $D_i$ (`Quantitative_decomposition.tex`, line 681). -/
noncomputable def tau (i : Fin N) (x : X) : X :=
  @dite X (x ∈ c.dom i) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x)

theorem mem_K_tau {i : Fin N} {x : X} (hx : x ∈ c.dom i) :
    (x, c.tau i x) ∈ c.K i := by
  change (x, @dite X (x ∈ c.dom i) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ x)) ∈
    c.K i
  split_ifs
  exact hx.choose_spec

theorem tau_eq_of_mem_K {i : Fin N} {x y : X} (h : (x, y) ∈ c.K i) :
    c.tau i x = y :=
  ((isPartialTranslationWithin_iff r (c.K i)).mp (c.isPartialTranslation i)).2.1
    x (c.tau i x) y (c.mem_K_tau ⟨y, h⟩) h

theorem mem_K_iff_dom_tau {i : Fin N} {x y : X} :
    (x, y) ∈ c.K i ↔ x ∈ c.dom i ∧ c.tau i x = y := by
  constructor
  · intro h
    exact ⟨⟨y, h⟩, c.tau_eq_of_mem_K h⟩
  · rintro ⟨hx, rfl⟩
    exact c.mem_K_tau hx

theorem dist_tau_le {i : Fin N} {x : X} (hx : x ∈ c.dom i) :
    dist x (c.tau i x) ≤ r :=
  ((isPartialTranslationWithin_iff r (c.K i)).mp (c.isPartialTranslation i)).1
    (x, c.tau i x) (c.mem_K_tau hx)

theorem tau_injOn (i : Fin N) : Set.InjOn (c.tau i) (c.dom i) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have h1 : (x₁, c.tau i x₁) ∈ c.K i := c.mem_K_tau hx₁
  have h2 : (x₂, c.tau i x₁) ∈ c.K i := heq ▸ c.mem_K_tau hx₂
  exact ((isPartialTranslationWithin_iff r (c.K i)).mp (c.isPartialTranslation i)).2.2
    (c.tau i x₁) x₁ x₂ h1 h2

theorem tau_inv_cancel {i : Fin N} {x : X} (hx : x ∈ c.dom i) :
    c.tau i x ∈ c.dom (c.inv i) ∧ c.tau (c.inv i) (c.tau i x) = x := by
  have hmem : (c.tau i x, x) ∈ c.K (c.inv i) := by
    rw [c.K_inv i, mem_relInv_iff]
    exact c.mem_K_tau hx
  exact (c.mem_K_iff_dom_tau.mp hmem)

/-- The weight ratio $\mathfrak{R}_i(x) := \frac{\mu(\tau_i(x))}{\mu(x)}$
(`Quantitative_decomposition.tex`, line 681). -/
noncomputable def ratio (u : Ell2 X ℂ) (i : Fin N) (x : X) : ℝ :=
  muPt u (c.tau i x) / muPt u x

lemma ratio_def (u : Ell2 X ℂ) (i : Fin N) (x : X) :
    c.ratio u i x = muPt u (c.tau i x) / muPt u x := by rfl

theorem ratio_pos (u : Ell2 X ℂ) {i : Fin N} {x : X}
    (hux : u x ≠ 0) (hutx : u (c.tau i x) ≠ 0) :
    0 < c.ratio u i x :=
  div_pos ((muPt_pos_iff u _).mpr hutx) ((muPt_pos_iff u _).mpr hux)

theorem ratio_inv_mul (u : Ell2 X ℂ) {i : Fin N} {x : X} (hx : x ∈ c.dom i)
    (hux : u x ≠ 0) (hutx : u (c.tau i x) ≠ 0) :
    c.ratio u (c.inv i) (c.tau i x) * c.ratio u i x = 1 := by
  rw [ratio_def, ratio_def, (c.tau_inv_cancel hx).2]
  have h1 : muPt u x ≠ 0 := ((muPt_pos_iff u x).mpr hux).ne'
  have h2 : muPt u (c.tau i x) ≠ 0 := ((muPt_pos_iff u _).mpr hutx).ne'
  field_simp [h1, h2]

theorem ratio_inv_eq (u : Ell2 X ℂ) {i : Fin N} {x : X} (hx : x ∈ c.dom i)
    (hux : u x ≠ 0) (hutx : u (c.tau i x) ≠ 0) :
    c.ratio u (c.inv i) (c.tau i x) = (c.ratio u i x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (c.ratio_inv_mul u hx hux hutx)

end SymmetricPartialTranslationCover

private theorem exists_greedy_coloring {X : Type u} [PseudoMetricSpace X]
    [Countable X] [Nonempty X] (hX : HasBoundedGeometry X) {r : ℝ} (hr : 0 ≤ r) :
    ∃ col : {p : X × X // dist p.1 p.2 ≤ r} → Fin (2 * ballGrowth X r),
      ∀ p q : {p : X × X // dist p.1 p.2 ≤ r},
        p ≠ q → (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2) → col p ≠ col q := by
  classical
  set M : ℕ := ballGrowth X r
  have hM : 0 < M := hX.pos_ballGrowth hr
  let E := {p : X × X // dist p.1 p.2 ≤ r}
  have : Countable E := Subtype.countable
  let enc : Encodable E := Encodable.ofCountable E
  let conflictsOf (q : E) (n : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun m : Fin n ↦
      ∃ p : E, enc.encode p = m.1 ∧ (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2)
  have hconf_card : ∀ (n : ℕ) (q : E), enc.encode q = n →
      (conflictsOf q n).card < 2 * M := by
    intro n q hqn
    rcases q with ⟨⟨x, y⟩, hxy⟩
    let S₁ : Finset X := (hX.finite_closedBall hr x).toFinset.erase y
    let S₂ : Finset X := (hX.finite_closedBall hr y).toFinset.erase x
    have hyB : y ∈ (hX.finite_closedBall hr x).toFinset := by
      rw [Set.Finite.mem_toFinset, Metric.mem_closedBall, dist_comm]
      exact hxy
    have hxB : x ∈ (hX.finite_closedBall hr y).toFinset := by
      rw [Set.Finite.mem_toFinset, Metric.mem_closedBall]
      exact hxy
    have hS₁ : S₁.card ≤ M - 1 := by
      rw [Finset.card_erase_of_mem hyB]
      have hcard : (hX.finite_closedBall hr x).toFinset.card ≤ M := by
        rw [← Set.ncard_eq_toFinset_card _ (hX.finite_closedBall hr x)]
        exact hX.ncard_closedBall_le_ballGrowth hr x
      omega
    have hS₂ : S₂.card ≤ M - 1 := by
      rw [Finset.card_erase_of_mem hxB]
      have hcard : (hX.finite_closedBall hr y).toFinset.card ≤ M := by
        rw [← Set.ncard_eq_toFinset_card _ (hX.finite_closedBall hr y)]
        exact hX.ncard_closedBall_le_ballGrowth hr y
      omega
    let T : Finset (X × X) := S₁.image (fun y' ↦ (x, y')) ∪ S₂.image (fun x' ↦ (x', y))
    have hT_lt : T.card < 2 * M := by
      have h1 : T.card ≤ (S₁.image (fun y' ↦ (x, y'))).card +
          (S₂.image (fun x' ↦ (x', y))).card := Finset.card_union_le _ _
      have h2 : (S₁.image (fun y' ↦ (x, y'))).card ≤ S₁.card := Finset.card_image_le
      have h3 : (S₂.image (fun x' ↦ (x', y))).card ≤ S₂.card := Finset.card_image_le
      omega
    let mapFn : Fin n → X × X := fun m ↦
      if h : ∃ p : E, enc.encode p = m.1 then h.choose.1 else (x, y)
    have hcard_le : (conflictsOf ⟨(x, y), hxy⟩ n).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn mapFn ?_ ?_
      · intro m hm
        simp only [conflictsOf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨p, hp_enc, hp_conf⟩
        have hex : ∃ p' : E, enc.encode p' = m.1 := ⟨p, hp_enc⟩
        have hmap : mapFn m = hex.choose.1 := by
          dsimp [mapFn]
          split_ifs
          rfl
        rw [hmap]
        have hpeq : hex.choose = p := enc.encode_injective (hex.choose_spec.trans hp_enc.symm)
        rw [hpeq]
        have hp_ne : p ≠ ⟨(x, y), hxy⟩ := by
          intro hcontra
          have h1 : enc.encode p = n := by rw [hcontra]; exact hqn
          have h2 : m.1 < n := m.2
          omega
        rw [Finset.mem_coe, Finset.mem_union]
        rcases hp_conf with hx_eq | hy_eq
        · left
          refine Finset.mem_image.mpr ⟨p.1.2, ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hy_eq
              apply hp_ne
              exact Subtype.ext (Prod.ext hx_eq hy_eq)
            · rw [Set.Finite.mem_toFinset, Metric.mem_closedBall, dist_comm, ← hx_eq]
              exact p.2
          · exact Prod.ext hx_eq.symm rfl
        · right
          refine Finset.mem_image.mpr ⟨p.1.1, ?_, ?_⟩
          · refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hx_eq
              apply hp_ne
              exact Subtype.ext (Prod.ext hx_eq hy_eq)
            · rw [Set.Finite.mem_toFinset, Metric.mem_closedBall, ← hy_eq]
              exact p.2
          · exact Prod.ext rfl hy_eq.symm
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [conflictsOf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] at hm₁ hm₂
        rcases hm₁ with ⟨p₁, hp₁, _⟩
        rcases hm₂ with ⟨p₂, hp₂, _⟩
        have hex₁ : ∃ p : E, enc.encode p = m₁.1 := ⟨p₁, hp₁⟩
        have hex₂ : ∃ p : E, enc.encode p = m₂.1 := ⟨p₂, hp₂⟩
        have h1 : mapFn m₁ = hex₁.choose.1 := by
          dsimp [mapFn]; split_ifs; rfl
        have h2 : mapFn m₂ = hex₂.choose.1 := by
          dsimp [mapFn]; split_ifs; rfl
        rw [h1, h2] at heq
        have hsub : hex₁.choose = hex₂.choose := Subtype.ext heq
        have hnat : m₁.1 = m₂.1 := by
          rw [← hex₁.choose_spec, ← hex₂.choose_spec, hsub]
        exact Fin.ext hnat
    exact lt_of_le_of_lt hcard_le hT_lt
  have hpick : ∀ s : Finset (Fin (2 * M)), s.card < 2 * M → ∃ c : Fin (2 * M), c ∉ s := by
    intro s hs
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (Fin (2 * M))) ⊆ s := fun c _ ↦ hnone c
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  let colorStep : ∀ n : ℕ, (∀ m < n, Fin (2 * M)) → Fin (2 * M) := fun n f ↦
    if hq : ∃ q : E, enc.encode q = n then
      let used : Finset (Fin (2 * M)) :=
        (conflictsOf hq.choose n).image (fun m : Fin n ↦ f m.1 m.2)
      have hlt : used.card < 2 * M :=
        lt_of_le_of_lt Finset.card_image_le (hconf_card n hq.choose hq.choose_spec)
      (hpick used hlt).choose
    else
      ⟨0, by omega⟩
  let colorAux : ℕ → Fin (2 * M) := WellFounded.fix Nat.lt_wfRel.wf colorStep
  have hcolor_notMem : ∀ (q : E) (m : Fin (enc.encode q)),
      m ∈ conflictsOf q (enc.encode q) →
        colorAux (enc.encode q) ≠ colorAux m.1 := by
    intro q m hm
    have hfix : colorAux (enc.encode q) =
        colorStep (enc.encode q) (fun k _ ↦ colorAux k) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf colorStep (enc.encode q)
    rw [hfix]
    have hq : ∃ q' : E, enc.encode q' = enc.encode q := ⟨q, rfl⟩
    dsimp only [colorStep]
    split_ifs
    have hqeq : hq.choose = q := enc.encode_injective hq.choose_spec
    have hm' : m ∈ conflictsOf hq.choose (enc.encode q) := by rwa [hqeq]
    let used : Finset (Fin (2 * M)) :=
      (conflictsOf hq.choose (enc.encode q)).image (fun k : Fin (enc.encode q) ↦ colorAux k.1)
    have hused : colorAux m.1 ∈ used := Finset.mem_image.mpr ⟨m, hm', rfl⟩
    have hnot := (hpick used (lt_of_le_of_lt Finset.card_image_le
      (hconf_card (enc.encode q) hq.choose hq.choose_spec))).choose_spec
    intro heq
    exact hnot (heq ▸ hused)
  refine ⟨fun p ↦ colorAux (enc.encode p), ?_⟩
  intro p q hpq hconf
  have hne : enc.encode p ≠ enc.encode q := fun h ↦ hpq (enc.encode_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (⟨enc.encode p, hlt⟩ : Fin (enc.encode q)) ∈ conflictsOf q (enc.encode q) := by
      simp only [conflictsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p, rfl, hconf⟩
    exact (hcolor_notMem q ⟨enc.encode p, hlt⟩ hm).symm
  · have hconf' : q.1.1 = p.1.1 ∨ q.1.2 = p.1.2 := hconf.imp Eq.symm Eq.symm
    have hm : (⟨enc.encode q, hgt⟩ : Fin (enc.encode p)) ∈ conflictsOf p (enc.encode p) := by
      simp only [conflictsOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, rfl, hconf'⟩
    exact hcolor_notMem p ⟨enc.encode q, hgt⟩ hm

/-- Existence of a symmetric partial translation cover of size $4 N_X(r)$ for any countable
nonempty metric space of bounded geometry (`Quantitative_decomposition.tex`, Equation (4.1),
lines 675–680). -/
theorem exists_symmetricPartialTranslationCover {X : Type u} [PseudoMetricSpace X]
    [Countable X] [Nonempty X] (hX : HasBoundedGeometry X) {r : ℝ} (hr : 0 ≤ r) :
    Nonempty (SymmetricPartialTranslationCover X r (4 * ballGrowth X r)) := by
  set M : ℕ := ballGrowth X r
  have hM : 0 < M := hX.pos_ballGrowth hr
  obtain ⟨col, hcol⟩ := exists_greedy_coloring hX hr
  let K' : Fin (2 * M) → Set (X × X) := fun j ↦
    {p : X × X | ∃ hp : dist p.1 p.2 ≤ r, col ⟨p, hp⟩ = j}
  have hK'_pt : ∀ j : Fin (2 * M), IsPartialTranslationWithin r (K' j) := by
    intro j
    rw [isPartialTranslationWithin_iff]
    refine ⟨fun p hp ↦ hp.choose, ?_, ?_⟩
    · intro x y₁ y₂ h1 h2
      by_contra hne
      rcases h1 with ⟨hp1, hc1⟩
      rcases h2 with ⟨hp2, hc2⟩
      have hpair : (⟨(x, y₁), hp1⟩ : {p : X × X // dist p.1 p.2 ≤ r}) ≠ ⟨(x, y₂), hp2⟩ := by
        intro h
        exact hne (congrArg (fun z ↦ z.1.2) h)
      exact hcol _ _ hpair (Or.inl rfl) (hc1.trans hc2.symm)
    · intro x z₁ z₂ h1 h2
      by_contra hne
      rcases h1 with ⟨hp1, hc1⟩
      rcases h2 with ⟨hp2, hc2⟩
      have hpair : (⟨(z₁, x), hp1⟩ : {p : X × X // dist p.1 p.2 ≤ r}) ≠ ⟨(z₂, x), hp2⟩ := by
        intro h
        exact hne (congrArg (fun z ↦ z.1.1) h)
      exact hcol _ _ hpair (Or.inr rfl) (hc1.trans hc2.symm)
  let inv : Fin (4 * M) → Fin (4 * M) := fun i ↦
    if h : i.1 < 2 * M then ⟨i.1 + 2 * M, by omega⟩ else ⟨i.1 - 2 * M, by omega⟩
  have hinv_lt : ∀ i : Fin (4 * M), i.1 < 2 * M → (inv i).1 = i.1 + 2 * M := fun i hi ↦ by
    dsimp [inv]; split_ifs; rfl
  have hinv_ge : ∀ i : Fin (4 * M), ¬ i.1 < 2 * M → (inv i).1 = i.1 - 2 * M := fun i hi ↦ by
    dsimp [inv]; split_ifs; rfl
  let K : Fin (4 * M) → Set (X × X) := fun i ↦
    if h : i.1 < 2 * M then K' ⟨i.1, h⟩ else relInv (K' ⟨i.1 - 2 * M, by omega⟩)
  refine ⟨⟨K, inv, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    ext
    by_cases h : i.1 < 2 * M
    · have h1 := hinv_lt i h
      have h2 := hinv_ge (inv i) (by omega)
      omega
    · have h1 := hinv_ge i h
      have h2 := hinv_lt (inv i) (by omega)
      omega
  · intro i
    by_cases h : i.1 < 2 * M
    · have h1 := hinv_lt i h
      have h2 : ¬ (inv i).1 < 2 * M := by omega
      dsimp [K]
      split_ifs
      congr 2
      ext
      dsimp
      omega
    · have h1 := hinv_ge i h
      have h2 : (inv i).1 < 2 * M := by omega
      dsimp [K]
      split_ifs
      rw [relInv_relInv]
      congr 1
      ext
      dsimp
      omega
  · intro i
    dsimp [K]
    split_ifs with h
    · exact hK'_pt ⟨i.1, h⟩
    · exact (hK'_pt ⟨i.1 - 2 * M, by omega⟩).relInv
  · ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [K] at hi
      split_ifs at hi with h
      · exact hi.choose
      · rw [mem_relInv_iff] at hi
        rw [dist_comm]
        exact hi.choose
    · intro hp
      let j := col ⟨p, hp⟩
      refine ⟨⟨j.1, by omega⟩, ?_⟩
      dsimp [K]
      split_ifs with h
      · exact ⟨hp, rfl⟩
      · exact absurd j.2 h

end PartialTranslationCover

/-! ## Expansion Domain with Controlled Weight Ratios (Lemma 4.4) -/

section ExpansionDomain

variable {X : Type u} [PseudoMetricSpace X]

omit [PseudoMetricSpace X] in
private theorem exists_mem_chain_superset {c : Set (Set X)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (s : Finset X) (hs : (s : Set X) ⊆ ⋃₀ c) :
    ∃ F ∈ c, (s : Set X) ⊆ F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hne with ⟨F, hF⟩
    exact ⟨F, hF, by simp⟩
  | insert x s _ ih =>
    have hx : x ∈ ⋃₀ c := hs (by simp)
    have hs' : (s : Set X) ⊆ ⋃₀ c := fun y hy ↦ hs (by simp [hy])
    rcases Set.mem_sUnion.mp hx with ⟨F₁, hF₁c, hxF₁⟩
    rcases ih hs' with ⟨F₂, hF₂c, hsF₂⟩
    rcases hc.total hF₁c hF₂c with h12 | h21
    · refine ⟨F₂, hF₂c, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset (h12 hxF₁) hsF₂
    · refine ⟨F₁, hF₁c, ?_⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset hxF₁ (hsF₂.trans h21)

private theorem exists_mem_chain_relBoundary_superset {c : Set (Set X)} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (W : Set X) (r : ℝ) (s : Finset X)
    (hs : (s : Set X) ⊆ relBoundary W r (⋃₀ c)) :
    ∃ F ∈ c, (s : Set X) ⊆ relBoundary W r F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hne with ⟨F, hF⟩
    exact ⟨F, hF, by simp⟩
  | insert x s _ ih =>
    have hx : x ∈ relBoundary W r (⋃₀ c) := hs (by simp)
    have hs' : (s : Set X) ⊆ relBoundary W r (⋃₀ c) := fun y hy ↦ hs (by simp [hy])
    rcases mem_relBoundary_iff.mp hx with ⟨⟨a, haU, hxa⟩, hxU, hxW⟩
    rcases Set.mem_sUnion.mp haU with ⟨F₁, hF₁c, haF₁⟩
    rcases ih hs' with ⟨F₂, hF₂c, hsF₂⟩
    have lift : ∀ {F F' : Set X}, F ∈ c → F' ∈ c → F ⊆ F' →
        ∀ y ∈ relBoundary W r (⋃₀ c), y ∈ relBoundary W r F → y ∈ relBoundary W r F' := by
      intro F F' _ hF'c hFF' y hyU hyF
      rcases mem_relBoundary_iff.mp hyU with ⟨_, hyNotU, hyW⟩
      rcases mem_relBoundary_iff.mp hyF with ⟨⟨b, hbF, hyb⟩, _, _⟩
      exact mem_relBoundary_iff.mpr
        ⟨⟨b, hFF' hbF, hyb⟩, fun hyF' ↦ hyNotU (Set.mem_sUnion.mpr ⟨F', hF'c, hyF'⟩), hyW⟩
    rcases hc.total hF₁c hF₂c with h12 | h21
    · refine ⟨F₂, hF₂c, ?_⟩
      rw [Finset.coe_insert]
      refine Set.insert_subset ?_ hsF₂
      exact mem_relBoundary_iff.mpr
        ⟨⟨a, h12 haF₁, hxa⟩, fun hxF₂ ↦ hxU (Set.mem_sUnion.mpr ⟨F₂, hF₂c, hxF₂⟩), hxW⟩
    · refine ⟨F₁, hF₁c, ?_⟩
      rw [Finset.coe_insert]
      refine Set.insert_subset ?_ (fun y hy ↦ lift hF₂c hF₁c h21 y (hs' hy) (hsF₂ hy))
      exact mem_relBoundary_iff.mpr
        ⟨⟨a, haF₁, hxa⟩, fun hxF₁ ↦ hxU (Set.mem_sUnion.mpr ⟨F₁, hF₁c, hxF₁⟩), hxW⟩

/-- **Lemma 4.4** (`lem:app domain of expansion`, `Quantitative_decomposition.tex`, lines
683–729): Under the standing hypotheses of Section 4.1 and a symmetric partial translation cover of
radius $L R$ and size $N > 0$, there exists $Y \subseteq X$ with
$\mu(Y) > (1 - 8 \varepsilon^2)(1 - \varepsilon^2)$ such that:
1. every $A \subseteq Y$ with $0 < \mu(A) \le \frac{1}{2} \mu(Y)$ satisfies
   $\mu(\partial^Y_{LR}(A)) > \frac{1}{4} \mu(A)$, and
2. for every $i$ and $x \in D_i \cap Y \cap \tau_i^{-1}(Y)$,
   $\frac{\varepsilon^2}{N} \le \mathfrak{R}_i(x) \le \frac{N}{\varepsilon^2}$. -/
theorem exists_expansion_domain {u : Ell2 X ℂ} (hu : ‖u‖ = 1) (hsupp : ∀ x : X, u x ≠ 0)
    {ε R : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 10)) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R (rankOneProj u))
    {L : ℕ} (hL : 1 / (4 * ε ^ 2) ≤ (1 + 1 / 28 : ℝ) ^ L)
    {N : ℕ} (hN : 0 < N)
    (cover : SymmetricPartialTranslationCover X ((L : ℝ) * R) N) :
    ∃ Y : Set X,
      (1 - 8 * ε ^ 2) * (1 - ε ^ 2) < muSet u Y ∧
      (∀ A ⊆ Y, 0 < muSet u A → muSet u A ≤ (1 / 2) * muSet u Y →
        (1 / 4 : ℝ) * muSet u A < muSet u (relBoundary Y ((L : ℝ) * R) A)) ∧
      (∀ (i : Fin N) (x : X), x ∈ cover.dom i → x ∈ Y → cover.tau i x ∈ Y →
        ε ^ 2 / (N : ℝ) ≤ cover.ratio u i x ∧ cover.ratio u i x ≤ (N : ℝ) / ε ^ 2) := by
  have hεpos : 0 < ε := hε.1
  have hεlt : ε < 1 / 10 := hε.2
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hεpos
  have hεsq_lt : ε ^ 2 < 1 / 100 := by nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := (L : ℝ) * R
  let Ai : Fin N → Set X := fun i ↦ {x ∈ cover.dom i | (N : ℝ) / ε ^ 2 < cover.ratio u i x}
  let Z : Set X := ⋃ i : Fin N, Ai i
  have hAi_lt : ∀ i : Fin N, muSet u (Ai i) < ε ^ 2 / (N : ℝ) := by
    intro i
    by_cases hne : (Ai i).Nonempty
    · let B : Set X := cover.tau i '' Ai i
      have hinj : Set.InjOn (cover.tau i) (Ai i) :=
        (cover.tau_injOn i).mono (fun x hx ↦ hx.1)
      let e : Ai i ≃ B := Equiv.Set.imageOfInjOn (cover.tau i) (Ai i) hinj
      have htsum_eq : (∑' x : Ai i, muPt u (cover.tau i x.1)) = muSet u B := by
        rw [muSet_eq_tsum_subtype u B]
        exact Equiv.tsum_eq e (fun y : B ↦ muPt u y.1)
      have hsumm_lhs : Summable fun x : Ai i ↦ ((N : ℝ) / ε ^ 2) * muPt u x.1 :=
        (summable_muPt_subtype u (Ai i)).mul_left _
      have hsumm_rhs : Summable fun x : Ai i ↦ muPt u (cover.tau i x.1) := by
        have h := summable_muPt_subtype u B
        exact (Equiv.summable_iff e).mpr h
      have hpt_lt : ∀ x : Ai i, ((N : ℝ) / ε ^ 2) * muPt u x.1 < muPt u (cover.tau i x.1) := by
        intro x
        have hpos : 0 < muPt u x.1 := (muPt_pos_iff u x.1).mpr (hsupp x.1)
        have hr : (N : ℝ) / ε ^ 2 < muPt u (cover.tau i x.1) / muPt u x.1 := x.2.2
        exact (lt_div_iff₀ hpos).mp hr
      rcases hne with ⟨x₀, hx₀⟩
      have hlt : (∑' x : Ai i, ((N : ℝ) / ε ^ 2) * muPt u x.1) <
          ∑' x : Ai i, muPt u (cover.tau i x.1) :=
        Summable.tsum_lt_tsum (i := ⟨x₀, hx₀⟩) (fun x ↦ (hpt_lt x).le) (hpt_lt ⟨x₀, hx₀⟩)
          hsumm_lhs hsumm_rhs
      rw [tsum_mul_left, ← muSet_eq_tsum_subtype u (Ai i), htsum_eq] at hlt
      have hB_le : muSet u B ≤ 1 := muSet_le_one hu B
      have hmul : ((N : ℝ) / ε ^ 2) * muSet u (Ai i) < 1 := hlt.trans_le hB_le
      have hpos : 0 < ε ^ 2 / (N : ℝ) := div_pos hεsq hNpos
      have hscaled := mul_lt_mul_of_pos_left hmul hpos
      have hcancel : (ε ^ 2 / (N : ℝ)) * (((N : ℝ) / ε ^ 2) * muSet u (Ai i)) =
          muSet u (Ai i) := by
        field_simp [hεsq.ne', hNpos.ne']
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, muSet_empty]
      exact div_pos hεsq hNpos
  have hZ_lt : muSet u Z < ε ^ 2 := by
    have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hsum_lt : (∑ i : Fin N, muSet u (Ai i)) < ∑ _i : Fin N, (ε ^ 2 / (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hfin_ne (fun i _ ↦ hAi_lt i)
    have hconst : (∑ _i : Fin N, (ε ^ 2 / (N : ℝ))) = ε ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    exact (muSet_iUnion_fin_le u Ai).trans_lt (hconst ▸ hsum_lt)
  have hZc_gt : 1 - ε ^ 2 < muSet u Zᶜ := by
    rw [muSet_compl_of_norm_eq_one hu Z]
    linarith
  have hZc_half : 1 / 2 ≤ muSet u Zᶜ := by linarith
  have hratio_Zc : ∀ (i : Fin N) (x : X), x ∈ cover.dom i → x ∈ Zᶜ → cover.tau i x ∈ Zᶜ →
      ε ^ 2 / (N : ℝ) ≤ cover.ratio u i x ∧ cover.ratio u i x ≤ (N : ℝ) / ε ^ 2 := by
    intro i x hxdom hxZc htxZc
    have hle : cover.ratio u i x ≤ (N : ℝ) / ε ^ 2 := by
      by_contra hgt
      push Not at hgt
      exact hxZc (Set.mem_iUnion.mpr ⟨i, ⟨hxdom, hgt⟩⟩)
    have hinv_le : cover.ratio u (cover.inv i) (cover.tau i x) ≤ (N : ℝ) / ε ^ 2 := by
      by_contra hgt
      push Not at hgt
      exact htxZc (Set.mem_iUnion.mpr ⟨cover.inv i, ⟨(cover.tau_inv_cancel hxdom).1, hgt⟩⟩)
    rw [cover.ratio_inv_eq u hxdom (hsupp x) (hsupp _)] at hinv_le
    have hrpos : 0 < cover.ratio u i x := cover.ratio_pos u (hsupp x) (hsupp _)
    have hge : ε ^ 2 / (N : ℝ) ≤ cover.ratio u i x := by
      have h1 := (inv_le_comm₀ hrpos (div_pos hNpos hεsq)).mp hinv_le
      simpa only [inv_div] using h1
    exact ⟨hge, hle⟩
  let S : Set (Set X) :=
    {F : Set X | F ⊆ Zᶜ ∧ muSet u F ≤ (1 / 2) * muSet u Zᶜ ∧
      muSet u (relBoundary Zᶜ r F) ≤ (1 / 2) * muSet u F}
  have hzorn : ∃ F : Set X, Maximal (· ∈ S) F := by
    refine zorn_subset S fun c hcS hc ↦ ?_
    by_cases hne : c.Nonempty
    · refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun F hFc ↦ Set.subset_sUnion_of_mem hFc⟩
      · exact Set.sUnion_subset fun F hFc ↦ (hcS hFc).1
      · refine muSet_le_of_finset_le u fun s hs ↦ ?_
        obtain ⟨F, hFc, hsF⟩ := exists_mem_chain_superset hc hne s hs
        exact (muSet_mono u hsF).trans (hcS hFc).2.1
      · refine muSet_le_of_finset_le u fun s hs ↦ ?_
        obtain ⟨F, hFc, hsF⟩ := exists_mem_chain_relBoundary_superset hc hne Zᶜ r s hs
        calc
          muSet u (s : Set X) ≤ muSet u (relBoundary Zᶜ r F) := muSet_mono u hsF
          _ ≤ (1 / 2) * muSet u F := (hcS hFc).2.2
          _ ≤ (1 / 2) * muSet u (⋃₀ c) :=
            mul_le_mul_of_nonneg_left (muSet_mono u (Set.subset_sUnion_of_mem hFc)) (by norm_num)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨∅, ⟨Set.empty_subset _, ?_, ?_⟩, fun _ h ↦ False.elim h⟩
      · rw [muSet_empty]
        exact mul_nonneg (by norm_num) (muSet_nonneg u _)
      · have hemp : relBoundary Zᶜ r (∅ : Set X) = ∅ := by
          ext x
          simp [mem_relBoundary_iff]
        rw [hemp, muSet_empty, mul_zero]
  obtain ⟨F, hFmax⟩ := hzorn
  have hFS : F ∈ S := hFmax.prop
  have hF_lt : muSet u F < 8 * ε ^ 2 * muSet u Zᶜ := by
    by_contra hge
    push Not at hge
    have hexp := muSet_relBoundary_gt_half hu hql hε hR hL hZc_half hFS.1 hge hFS.2.1
    linarith [hFS.2.2]
  let Y : Set X := Zᶜ \ F
  have hYZc : Y ⊆ Zᶜ := Set.sdiff_subset
  refine ⟨Y, ?_, ?_, ?_⟩
  · have hY_eq : muSet u Y = muSet u Zᶜ - muSet u F := muSet_sdiff u hFS.1
    have h1 : (1 - 8 * ε ^ 2) * muSet u Zᶜ < muSet u Y := by linarith
    have hcoeff : 0 < 1 - 8 * ε ^ 2 := by linarith
    have h2 : (1 - 8 * ε ^ 2) * (1 - ε ^ 2) < (1 - 8 * ε ^ 2) * muSet u Zᶜ :=
      mul_lt_mul_of_pos_left hZc_gt hcoeff
    exact h2.trans h1
  · intro A hAY hApos hA_le_half
    have hAZc : A ⊆ Zᶜ := hAY.trans hYZc
    have hdisj : Disjoint A F := Set.disjoint_left.mpr fun x hxA hxF ↦ (hAY hxA).2 hxF
    by_cases hcase : muSet u A ≤ (1 / 2) * muSet u Zᶜ - muSet u F
    · have hAF_sub : A ∪ F ⊆ Zᶜ := Set.union_subset hAZc hFS.1
      have hAF_mu : muSet u (A ∪ F) = muSet u A + muSet u F :=
        muSet_union_of_disjoint u hdisj
      have hAF_le : muSet u (A ∪ F) ≤ (1 / 2) * muSet u Zᶜ := by linarith
      have hAF_notMem : A ∪ F ∉ S := by
        intro hmem
        have hsub : A ∪ F ⊆ F := hFmax.le_of_ge hmem Set.subset_union_right
        obtain ⟨x, hxA⟩ := (muSet_pos_iff_nonempty hsupp A).mp hApos
        exact Set.disjoint_left.mp hdisj hxA (hsub (Or.inl hxA))
      have hAF_bd_gt : (1 / 2) * muSet u (A ∪ F) < muSet u (relBoundary Zᶜ r (A ∪ F)) := by
        by_contra hle
        push Not at hle
        exact hAF_notMem ⟨hAF_sub, hAF_le, hle⟩
      have hbd_sub : relBoundary Zᶜ r (A ∪ F) ⊆ relBoundary Zᶜ r F ∪ relBoundary Y r A := by
        intro x hx
        rcases mem_relBoundary_iff.mp hx with ⟨⟨b, hbAF, hxb⟩, hxNotAF, hxZc⟩
        have hxNotA : x ∉ A := fun h ↦ hxNotAF (Or.inl h)
        have hxNotF : x ∉ F := fun h ↦ hxNotAF (Or.inr h)
        rcases hbAF with hbA | hbF
        · exact Or.inr (mem_relBoundary_iff.mpr ⟨⟨b, hbA, hxb⟩, hxNotA, ⟨hxZc, hxNotF⟩⟩)
        · exact Or.inl (mem_relBoundary_iff.mpr ⟨⟨b, hbF, hxb⟩, hxNotF, hxZc⟩)
      have hbd_le : muSet u (relBoundary Zᶜ r (A ∪ F)) ≤
          muSet u (relBoundary Zᶜ r F) + muSet u (relBoundary Y r A) :=
        (muSet_mono u hbd_sub).trans (muSet_union_le u _ _)
      linarith [hFS.2.2]
    · push Not at hcase
      have hA_le_Zc : muSet u A ≤ (1 / 2) * muSet u Zᶜ :=
        hA_le_half.trans (mul_le_mul_of_nonneg_left (muSet_mono u hYZc) (by norm_num))
      have hA_gt : (1 / 2 - 8 * ε ^ 2) * muSet u Zᶜ < muSet u A := by linarith
      have hA_ge : 8 * ε ^ 2 * muSet u Zᶜ ≤ muSet u A := by
        have h1 : 8 * ε ^ 2 ≤ 1 / 2 - 8 * ε ^ 2 := by linarith
        exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans hA_gt.le
      have hbd_Zc : (1 / 2 : ℝ) * muSet u A < muSet u (relBoundary Zᶜ r A) :=
        muSet_relBoundary_gt_half hu hql hε hR hL hZc_half hAZc hA_ge hA_le_Zc
      have hsdiff_sub : relBoundary Zᶜ r A \ F ⊆ relBoundary Y r A := by
        intro x ⟨hx, hxF⟩
        rcases mem_relBoundary_iff.mp hx with ⟨hxN, hxA, hxZc⟩
        exact mem_relBoundary_iff.mpr ⟨hxN, hxA, ⟨hxZc, hxF⟩⟩
      have hbd_Y_ge : muSet u (relBoundary Zᶜ r A) - muSet u F ≤
          muSet u (relBoundary Y r A) :=
        (muSet_sdiff_ge u (relBoundary Zᶜ r A) F).trans (muSet_mono u hsdiff_sub)
      have hA_two_fifths : (2 / 5 : ℝ) * muSet u Zᶜ < muSet u A := by
        have h1 : (2 / 5 : ℝ) ≤ 1 / 2 - 8 * ε ^ 2 := by linarith
        exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans_lt hA_gt
      have hF_small : muSet u F < (1 / 4 : ℝ) * muSet u A := by
        have h1 : 8 * ε ^ 2 * muSet u Zᶜ < 8 * ε ^ 2 * ((5 / 2 : ℝ) * muSet u A) :=
          mul_lt_mul_of_pos_left (by linarith) (by linarith)
        have h2 : 8 * ε ^ 2 * ((5 / 2 : ℝ) * muSet u A) ≤ (1 / 4 : ℝ) * muSet u A := by
          have hc : 20 * ε ^ 2 ≤ (1 / 4 : ℝ) := by linarith
          calc
            8 * ε ^ 2 * ((5 / 2 : ℝ) * muSet u A) = (20 * ε ^ 2) * muSet u A := by ring
            _ ≤ (1 / 4 : ℝ) * muSet u A := mul_le_mul_of_nonneg_right hc hApos.le
        exact hF_lt.trans (h1.trans_le h2)
      linarith
  · intro i x hxdom hxY htxY
    exact hratio_Zc i x hxdom (hYZc hxY) (hYZc htxY)

end ExpansionDomain

end Papers.arxiv_2609_23004

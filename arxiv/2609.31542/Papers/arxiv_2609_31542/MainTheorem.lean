module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dilworth, Denka Kutzarova, Mikhail
   Ostrovskii, Thomas Speckhofer, "Quotients of $L_1$ by subsequences of the Haar system have
   cotype 2", arXiv:2609.31542, https://arxiv.org/abs/2609.31542v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.FractionalKhintchine
public import Papers.arxiv_2609_31542.BourgainDavis
public import Papers.arxiv_2609_31542.MartingaleConjugation

/-!
# Cotype $2$ for Quotients of $L_1$ by Subsequences of the Haar System

This module completes the formalization of Dilworth, Kutzarova, Ostrovskii, and Speckhofer,
*Quotients of $L_1$ by subsequences of the Haar system have cotype 2* (`arXiv:2609.31542v1`),
combining the dyadic martingale conjugation of `Papers.arxiv_2609_31542.MartingaleConjugation`,
the Bourgain–Davis $(2, 1/2)$ martingale transform inequality of
`Papers.arxiv_2609_31542.BourgainDavis`, and the scalar $p = 1 / 2$ Khintchine inequality and
Rademacher cotype criteria of `PaperLib.Analysis.Normed.FractionalKhintchine`:

1. **Weighted mixed-norm inequality for $P_w$**:
   for every $N \ge 0$, $\mathcal{A} \subseteq \mathcal{D}_N$, strictly positive weight
   $w \in L_1^N$, and $f_1, \ldots, f_n \in L_1^N$,
   $\int (\frac{1}{n} \sum_{i=1}^n |P_w f_i|^{1/2})^4 \, \frac{dt}{w} \le
   C_{1/2}^2 \int (\frac{1}{n} \sum_{i=1}^n |f_i|)^2 \, \frac{dt}{w}$, together with its uniform
   finite-index expectation form `weighted_haar_projection_mixed_norm_fintype`.
2. **Uniform finite-level cotype-$2$ estimate**:
   choosing near-optimal coset representatives $F_\varepsilon \in \sum_j \varepsilon_j x_j + Y$,
   setting $w = \mathbb{E}_\varepsilon |F_\varepsilon| + \eta \mathbf{1}_{[0, 1)} \in L_1^N$,
   projecting via $z_j = P_w x_j$, and combining the weighted mixed-norm inequality,
   Cauchy–Schwarz, Minkowski's integral inequality on $L_1^N$, and scalar Khintchine at $p = 1/2$
   yields $(\sum_{j=1}^n \|x_j + Y\|_{L_1/Y}^2)^{1/2} \le C \, \mathbb{E}_\varepsilon
   \|\sum_{j=1}^n \varepsilon_j x_j + Y\|_{L_1/Y}$ with explicit universal constant
   `haarQuotientCotypeConst` $= 2\sqrt{2} \, C_{1/2} = 1024 + 1152\sqrt{2}$.
3. **Cotype $2$ for $L_1 / \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$**:
   by $L_1$-density of $\bigcup_N L_1^N$ and finite-level approximation inside
   $\mathrm{span}\{h_I : I \in \mathcal{A}\}$, for every $\mathcal{A} \subseteq \mathcal{D}$ the
   quotient Banach space $L_1([0, 1)) / \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ has
   Rademacher cotype $2$ with uniform constant `Real.toNNReal haarQuotientCotypeConst`.
4. **Non-degenerate infinite-dimensional witness**:
   for the even-level dyadic collection $\mathcal{A}_{\mathrm{even}} = \{I \in \mathcal{D} :
   |I| = 2^{-2k}\}$, both the closed Haar subspace $Y$ and the quotient space $L_1([0, 1)) / Y$
   are infinite-dimensional while $L_1([0, 1)) / Y$ has cotype $2$.

## Main declarations

* `Papers.arxiv_2609_31542.weighted_haar_projection_mixed_norm`,
  `Papers.arxiv_2609_31542.weighted_haar_projection_mixed_norm_fintype`: weighted $(2, 1/2)$
  mixed-norm inequality for the complementary $w$-orthogonal projection $P_w$.
* `Papers.arxiv_2609_31542.haarQuotientCotypeConst`,
  `Papers.arxiv_2609_31542.haarQuotientCotypeConst_pos`,
  `Papers.arxiv_2609_31542.haarQuotientCotypeConst_eq`: explicit universal cotype-$2$ constant
  $2\sqrt{2} \, C_{1/2} = 1024 + 1152\sqrt{2}$ for Haar quotients of $L_1$.
* `Papers.arxiv_2609_31542.rademacherWeight`,
  `Papers.arxiv_2609_31542.integral_rademacherWeight_eq`,
  `Papers.arxiv_2609_31542.integral_rademacher_weightedHaarProj_rpow_half_pow_four_div_le`,
  `Papers.arxiv_2609_31542.integral_rademacher_weightedHaarProj_rpow_half_sq_le`: regularized
  Rademacher weight $w$, mass identity, and fourth-moment and Cauchy–Schwarz estimates for
  $z_j = P_w x_j$.
* `Papers.arxiv_2609_31542.haar_quotient_finite_cotype_two_explicit`,
  `Papers.arxiv_2609_31542.haar_quotient_finite_cotype_two`: uniform cotype-$2$ estimate on
  finite-level Haar quotients $L_1^N / \mathrm{span}\{h_I : I \in \mathcal{A}\}$.
* `Papers.arxiv_2609_31542.haar_quotient_hasCotype_two_uniform`,
  `Papers.arxiv_2609_31542.haar_quotient_hasCotype_two`: Rademacher cotype $2$ of
  $L_1([0, 1)) / \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ for arbitrary
  $\mathcal{A} \subseteq \mathcal{D}$.
* `Papers.arxiv_2609_31542.evenLevelDyadicIntervals`,
  `Papers.arxiv_2609_31542.not_finiteDimensional_haarClosedSpan_evenLevelDyadicIntervals`,
  `Papers.arxiv_2609_31542.not_finiteDimensional_quotient_evenLevelDyadicIntervals`,
  `Papers.arxiv_2609_31542.evenLevel_haar_quotient_witness`: infinite-dimensional
  intended-domain witness.

## Source correspondence

* `main.tex`:
  - `\label{prop:weighted}` and `\label{eq:weighted}` (Section 2, lines 147–154):
    `Papers.arxiv_2609_31542.weighted_haar_projection_mixed_norm`,
    `Papers.arxiv_2609_31542.weighted_haar_projection_mixed_norm_fintype`.
  - `\label{eq:A-w}` (Section 3, lines 260–268):
    `Papers.arxiv_2609_31542.rademacherWeight`,
    `Papers.arxiv_2609_31542.integral_rademacherWeight_eq`.
  - `\label{eq:bourgain-davis-consequence}` (Section 3, lines 278–285):
    `Papers.arxiv_2609_31542.integral_rademacher_weightedHaarProj_rpow_half_pow_four_div_le`.
  - `\label{eq:cauchy-schwarz-estimate}` (Section 3, lines 286–293):
    `Papers.arxiv_2609_31542.integral_rademacher_weightedHaarProj_rpow_half_sq_le`.
  - `\label{thm:main}` and `\label{eq:main}` (Section 1, lines 121–130, and Section 3,
    lines 252–304):
    `Papers.arxiv_2609_31542.haarQuotientCotypeConst`,
    `Papers.arxiv_2609_31542.haar_quotient_finite_cotype_two_explicit`,
    `Papers.arxiv_2609_31542.haar_quotient_finite_cotype_two`.
  - `\label{thm:main-intro}` (Section 1, lines 94–96 and line 119):
    `Papers.arxiv_2609_31542.haar_quotient_hasCotype_two_uniform`,
    `Papers.arxiv_2609_31542.haar_quotient_hasCotype_two`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Papers.arxiv_2609_31542

namespace Papers.arxiv_2609_31542

/-! ### 1. Weighted Mixed-Norm Inequality for $P_w$ -/

/-- Weighted $(2, 1/2)$ mixed-norm inequality for the complementary $w$-orthogonal projection
$P_w$ on $L_1^N$: for $\mathcal{A} \subseteq \mathcal{D}_N$, strictly positive $w \in L_1^N$,
$n \ge 1$, and $f_1, \ldots, f_n \in L_1^N$,
$\int (\frac{1}{n} \sum_{i=1}^n |P_w f_i|^{1/2})^4 \, \frac{dt}{w} \le
C_{1/2}^2 \int (\frac{1}{n} \sum_{i=1}^n |f_i|)^2 \, \frac{dt}{w}$. -/
theorem weighted_haar_projection_mixed_norm
    {N : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    {w : Lp ℝ 1 unitIntervalMeasure} (hw_mem : w ∈ haarLevelSubspace N)
    (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {n : ℕ} (hn : 1 ≤ n) {f : Fin n → Lp ℝ 1 unitIntervalMeasure}
    (hf : ∀ i, f i ∈ haarLevelSubspace N) :
    ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n,
        |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) ^ 4 /
        w t ∂unitIntervalMeasure ≤
      bourgainDavisConst (1 / 2) ^ 2 *
        ∫ t, ((1 / (n : ℝ)) * ∑ i : Fin n, |(f i : ℝ → ℝ) t|) ^ 2 /
          w t ∂unitIntervalMeasure := by
  let ν := weightedConjMeasure N 𝒜 w
  let g : Fin n → ℝ → ℝ := fun i t ↦
    haarLevelRep N (f i) t / haarLevelRep N (weightedHaarProj N 𝒜 w constOneLp) t
  have ha_meas : ∀ k < N + 1, StronglyMeasurable[dyadicFiltration k]
      (haarElimMultiplier 𝒜 (k + 1)) :=
    fun k _ ↦ stronglyMeasurable_haarElimMultiplier_succ 𝒜 k
  have ha_bdd : ∀ k < N + 1, ∀ᵐ t ∂ν, |haarElimMultiplier 𝒜 (k + 1) t| ≤ 1 :=
    fun k _ ↦ ae_of_all _ (abs_haarElimMultiplier_le_one 𝒜 (k + 1))
  have hg_int : ∀ i : Fin n, Integrable (g i) ν := fun i ↦
    (memLp_haarLevelRep_div_weightedHaarProj_constOneLp h𝒜 hw_mem hw_pos (f i) 1 ν).integrable
      le_rfl
  have hg_avg : MemLp (fun t ↦ (1 / (n : ℝ)) * ∑ i : Fin n, |g i t|) 2 ν :=
    memLp_avg_abs_haarLevelRep_div h𝒜 hw_mem hw_pos f ν
  have hbd := bourgain_davis_half (μ := ν) (ℱ := dyadicFiltration) (m := N + 1)
    ha_meas ha_bdd hn hg_int hg_avg
  simp only [condExpMartingaleTransform_def] at hbd
  rwa [integral_weightedConjMeasure_martingaleTransform_rpow_half_pow_four h𝒜 hw_mem hw_pos hf,
    integral_weightedConjMeasure_avg_abs_sq h𝒜 hw_mem hw_pos hf] at hbd

/-- Uniform finite-expectation form of `weighted_haar_projection_mixed_norm` over any nonempty
finite index type $\iota$. -/
theorem weighted_haar_projection_mixed_norm_fintype
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {N : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    {w : Lp ℝ 1 unitIntervalMeasure} (hw_mem : w ∈ haarLevelSubspace N)
    (hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t)
    {f : ι → Lp ℝ 1 unitIntervalMeasure} (hf : ∀ i, f i ∈ haarLevelSubspace N) :
    ∫ t, (𝔼 i : ι,
        |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) ^ 4 /
        w t ∂unitIntervalMeasure ≤
      bourgainDavisConst (1 / 2) ^ 2 *
        ∫ t, (𝔼 i : ι, |(f i : ℝ → ℝ) t|) ^ 2 /
          w t ∂unitIntervalMeasure := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin := weighted_haar_projection_mixed_norm h𝒜 hw_mem hw_pos Fintype.card_pos
    (f := fun j ↦ f (e.symm j)) (fun j ↦ hf (e.symm j))
  have hexpL (t : ℝ) : (𝔼 i : ι, |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) =
      (1 / (Fintype.card ι : ℝ)) * ∑ j : Fin (Fintype.card ι),
        |(weightedHaarProj N 𝒜 w (f (e.symm j)) : ℝ → ℝ) t| ^ (1 / 2 : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card,
      ← e.symm.sum_comp (fun i ↦ |(weightedHaarProj N 𝒜 w (f i) : ℝ → ℝ) t| ^ (1 / 2 : ℝ)),
      one_div_mul_eq_div]
  have hexpR (t : ℝ) : (𝔼 i : ι, |(f i : ℝ → ℝ) t|) =
      (1 / (Fintype.card ι : ℝ)) * ∑ j : Fin (Fintype.card ι), |(f (e.symm j) : ℝ → ℝ) t| := by
    rw [Fintype.expect_eq_sum_div_card,
      ← e.symm.sum_comp (fun i ↦ |(f i : ℝ → ℝ) t|), one_div_mul_eq_div]
  simpa only [hexpL, hexpR] using hfin

/-! ### 2. Finite-Level Haar Quotient Cotype-$2$ Estimate -/

/-- Explicit universal constant $C = 2\sqrt{2} \, C_{1/2}$ in the cotype-$2$ inequality for
quotients of $L_1$ by subsequences of the Haar system, where $C_{1/2}$ is
`bourgainDavisConst (1 / 2)`. -/
noncomputable def haarQuotientCotypeConst : ℝ :=
  2 * √2 * bourgainDavisConst (1 / 2)

/-- Definitional formula for `haarQuotientCotypeConst`. -/
theorem haarQuotientCotypeConst_def :
    haarQuotientCotypeConst = 2 * √2 * bourgainDavisConst (1 / 2) := by rfl

/-- Strict positivity of `haarQuotientCotypeConst`. -/
theorem haarQuotientCotypeConst_pos : 0 < haarQuotientCotypeConst := by
  rw [haarQuotientCotypeConst_def]
  exact mul_pos (by positivity) bourgainDavisConst_half_pos

/-- Closed-form evaluation $\mathrm{haarQuotientCotypeConst} = 1024 + 1152\sqrt{2}$. -/
theorem haarQuotientCotypeConst_eq : haarQuotientCotypeConst = 1024 + 1152 * √2 := by
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  rw [haarQuotientCotypeConst_def, bourgainDavisConst_half]
  calc 2 * √2 * (576 + 256 * √2) = 1152 * √2 + 512 * √2 ^ 2 := by ring
    _ = 1024 + 1152 * √2 := by rw [hsq2]; ring

private lemma haarLevelRep_dyadicStepEquiv (N : ℕ) (c : Fin (2 ^ (N + 1)) → ℝ) (t : ℝ) :
    haarLevelRep N (dyadicStepEquiv N c : Lp ℝ 1 unitIntervalMeasure) t =
      ∑ m : Fin (2 ^ (N + 1)), (dyadicAtom (N + 1) m).indicator (fun _ ↦ c m) t := by
  rw [coe_dyadicStepEquiv_apply, haarLevelRep_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [haarLevelRep_smul, haarLevelRep_indLp_dyadicAtom le_rfl m, Pi.smul_apply, smul_eq_mul]
  by_cases hm : t ∈ dyadicAtom (N + 1) m <;> simp [hm]

/-- The finite-level step subspace $L_1^N$ is closed under the lattice modulus $|u|$, and
`haarLevelRep N |u|` equals `|haarLevelRep N u|` everywhere on $\mathbb{R}$. -/
theorem abs_mem_haarLevelSubspace {N : ℕ} {u : Lp ℝ 1 unitIntervalMeasure}
    (hu : u ∈ haarLevelSubspace N) :
    |u| ∈ haarLevelSubspace N ∧ ∀ t : ℝ, haarLevelRep N |u| t = |haarLevelRep N u t| := by
  let c : Fin (2 ^ (N + 1)) → ℝ := fun m ↦ |(dyadicStepEquiv N).symm ⟨u, hu⟩ m|
  let v : Lp ℝ 1 unitIntervalMeasure := dyadicStepEquiv N c
  have hv_mem : v ∈ haarLevelSubspace N := (dyadicStepEquiv N c).2
  have hv_rep : ∀ t : ℝ, haarLevelRep N v t = |haarLevelRep N u t| := fun t ↦ by
    rw [haarLevelRep_dyadicStepEquiv]
    by_cases ht : t ∈ unitIntervalIco
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ ht)
      rw [Finset.sum_eq_single m
        (fun i _ him ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne him.symm) hm) _)
        (fun h ↦ (h (Finset.mem_univ m)).elim),
        Set.indicator_of_mem hm, haarLevelRep_of_mem_dyadicAtom N u hm]
      rfl
    · rw [haarLevelRep_of_notMem_unitIntervalIco N u ht, abs_zero]
      exact Finset.sum_eq_zero fun m _ ↦
        Set.indicator_of_notMem (fun hm ↦ ht (dyadicAtom_subset_unitIntervalIco (N + 1) m hm)) _
  have h_eq : |u| = v := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_abs u, haarLevelRep_ae_eq hu, haarLevelRep_ae_eq hv_mem]
      with t h_abs hu_ae hv_ae
    rw [h_abs, ← hv_ae, hv_rep t, hu_ae]
  exact ⟨h_eq ▸ hv_mem, fun t ↦ by rw [h_eq, hv_rep t]⟩

private lemma units_smul_mem_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (δ : ℤˣ) {v : E} (hv : v ∈ S) : δ • v ∈ S := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · simpa using hv
  · simpa [Units.smul_def] using S.neg_mem hv

private lemma map_units_smul_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (δ : ℤˣ) (v : E) :
    L (δ • v) = δ • L v := by
  rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [Units.smul_def]

private lemma coeFn_finset_sum_Lp {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 1 unitIntervalMeasure) :
    ((∑ i ∈ s, g i : Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ ∑ i ∈ s, (g i : ℝ → ℝ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 1 unitIntervalMeasure] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with t hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private lemma coeFn_units_smul_Lp (δ : ℤˣ) (u : Lp ℝ 1 unitIntervalMeasure) :
    ((δ • u : Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ δ • (u : ℝ → ℝ) t := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · filter_upwards with t; simp
  · have hu : (-1 : ℤˣ) • u = -u := by simp [Units.smul_def]
    rw [hu]
    filter_upwards [Lp.coeFn_neg u] with t hneg
    rw [hneg, Pi.neg_apply]; simp [Units.smul_def]

private lemma coeFn_sum_units_smul_Lp {n : ℕ} (ε : Fin n → ℤˣ)
    (z : Fin n → Lp ℝ 1 unitIntervalMeasure) :
    ((∑ j : Fin n, ε j • z j : Lp ℝ 1 unitIntervalMeasure) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ ∑ j : Fin n, ε j • (z j : ℝ → ℝ) t := by
  filter_upwards [coeFn_finset_sum_Lp Finset.univ (fun j : Fin n ↦ ε j • z j),
    ae_all_iff.mpr (fun j : Fin n ↦ coeFn_units_smul_Lp (ε j) (z j))] with t hsum hj
  rw [hsum]; exact Finset.sum_congr rfl fun j _ ↦ hj j

/-- Regularized Rademacher weight $w = \mathbb{E}_\varepsilon |F_\varepsilon| +
\eta \mathbf{1}_{[0, 1)}$ in $L_1([0, 1))$. -/
noncomputable def rademacherWeight {n : ℕ} (F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure)
    (η : ℝ) : Lp ℝ 1 unitIntervalMeasure :=
  (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ • (∑ ε : Fin n → ℤˣ, |F ε|) + η • constOneLp

/-- Definitional formula for `rademacherWeight`. -/
theorem rademacherWeight_def {n : ℕ} (F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure) (η : ℝ) :
    rademacherWeight F η =
      (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ • (∑ ε : Fin n → ℤˣ, |F ε|) + η • constOneLp := by rfl

/-- When each $F_\varepsilon$ belongs to $L_1^N$, `rademacherWeight F η` belongs to $L_1^N$. -/
theorem rademacherWeight_mem_haarLevelSubspace {N n : ℕ}
    {F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure}
    (hF : ∀ ε, F ε ∈ haarLevelSubspace N) (η : ℝ) :
    rademacherWeight F η ∈ haarLevelSubspace N := by
  rw [rademacherWeight_def]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ε _ ↦ (abs_mem_haarLevelSubspace (hF ε)).1))
    (Submodule.smul_mem _ _ (constOneLp_mem_haarLevelSubspace N))

private lemma haarLevelRep_rademacherWeight {N n : ℕ}
    {F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure}
    (hF : ∀ ε, F ε ∈ haarLevelSubspace N) (η : ℝ) {t : ℝ} (ht : t ∈ unitIntervalIco) :
    haarLevelRep N (rademacherWeight F η) t =
      (𝔼 ε : Fin n → ℤˣ, |haarLevelRep N (F ε) t|) + η := by
  rw [rademacherWeight_def, haarLevelRep_add, haarLevelRep_smul, haarLevelRep_sum,
    haarLevelRep_smul, haarLevelRep_constOneLp]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Set.indicator_of_mem ht, Pi.one_apply, mul_one, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]
  congr 2; exact Finset.sum_congr rfl fun ε _ ↦ (abs_mem_haarLevelSubspace (hF ε)).2 t

/-- Almost-everywhere pointwise formula for `rademacherWeight F η`. -/
theorem coeFn_rademacherWeight_ae_eq {n : ℕ}
    (F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure) (η : ℝ) :
    (rademacherWeight F η : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun t ↦ (𝔼 ε : Fin n → ℤˣ, |(F ε : ℝ → ℝ) t|) + η := by
  rw [rademacherWeight_def]
  let S : Lp ℝ 1 unitIntervalMeasure := ∑ ε : Fin n → ℤˣ, |F ε|
  let c : ℝ := (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹
  filter_upwards [Lp.coeFn_add (c • S) (η • constOneLp), Lp.coeFn_smul c S,
    coeFn_finset_sum_Lp Finset.univ (fun ε : Fin n → ℤˣ ↦ |F ε|),
    ae_all_iff.mpr (fun ε : Fin n → ℤˣ ↦ Lp.coeFn_abs (F ε)),
    Lp.coeFn_smul η constOneLp, coeFn_constOneLp, ae_mem_unitIntervalIco]
    with t hadd hsmulS hsum habs hsmul1 h1 ht
  rw [hadd, Pi.add_apply, hsmulS, Pi.smul_apply, smul_eq_mul, hsum, hsmul1, Pi.smul_apply,
    smul_eq_mul, h1, Set.indicator_of_mem ht, Pi.one_apply, mul_one,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  congr 2; exact Finset.sum_congr rfl fun ε _ ↦ habs ε

/-- Strict almost-everywhere positivity of `rademacherWeight F η` for $\eta > 0$. -/
theorem rademacherWeight_ae_pos {N n : ℕ}
    {F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure}
    (hF : ∀ ε, F ε ∈ haarLevelSubspace N) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ t ∂unitIntervalMeasure, 0 < rademacherWeight F η t := by
  rw [ae_pos_iff_forall_haarLevelRep_pos (rademacherWeight_mem_haarLevelSubspace hF η)]
  intro t ht; rw [haarLevelRep_rademacherWeight hF η ht]
  exact add_pos_of_nonneg_of_pos (expect_nonneg fun _ _ ↦ abs_nonneg _) hη

/-- Exact mass identity $\int w = \mathbb{E}_\varepsilon \|F_\varepsilon\|_{L_1} + \eta$ for
`rademacherWeight`. -/
theorem integral_rademacherWeight_eq {n : ℕ}
    (F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure) (η : ℝ) :
    ∫ t, rademacherWeight F η t ∂unitIntervalMeasure =
      (𝔼 ε : Fin n → ℤˣ, ‖F ε‖) + η := by
  rw [integral_congr_ae (coeFn_rademacherWeight_ae_eq F η)]
  have hint_abs : ∀ ε : Fin n → ℤˣ,
      Integrable (fun t ↦ |(F ε : ℝ → ℝ) t|) unitIntervalMeasure :=
    fun ε ↦ (L1.integrable_coeFn (F ε)).norm
  have hint_exp : Integrable (fun t ↦ 𝔼 ε : Fin n → ℤˣ, |(F ε : ℝ → ℝ) t|) unitIntervalMeasure := by
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (integrable_finsetSum Finset.univ fun ε _ ↦ hint_abs ε).const_mul _
  rw [integral_add hint_exp (integrable_const η), integral_const, probReal_univ, one_smul]
  congr 1
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, integral_const_mul]
  rw [integral_finsetSum Finset.univ fun ε _ ↦ hint_abs ε]
  congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [L1.norm_eq_integral_norm]; rfl

/-- Weighted fourth-moment consequence of the Bourgain–Davis mixed-norm inequality for the
projected vectors $z_j = P_w x_j$ under $w = \mathbb{E}_\varepsilon |F_\varepsilon| +
\eta \mathbf{1}_{[0, 1)}$. -/
theorem integral_rademacher_weightedHaarProj_rpow_half_pow_four_div_le
    {N n : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (hn : 1 ≤ n)
    {x : Fin n → Lp ℝ 1 unitIntervalMeasure} (hx : ∀ j, x j ∈ haarLevelSubspace N)
    {y : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure} (hy : ∀ ε, y ε ∈ haarSpan 𝒜)
    {η : ℝ} (hη : 0 < η) :
    let F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure := fun ε ↦ (∑ j : Fin n, ε j • x j) + y ε
    let w := rademacherWeight F η
    let z : Fin n → Lp ℝ 1 unitIntervalMeasure := fun j ↦ weightedHaarProj N 𝒜 w (x j)
    ∫ t, (𝔼 ε : Fin n → ℤˣ,
        |(∑ j : Fin n, ε j • z j : Lp ℝ 1 unitIntervalMeasure) t| ^ (1 / 2 : ℝ)) ^ 4 /
        w t ∂unitIntervalMeasure ≤
      bourgainDavisConst (1 / 2) ^ 2 * (𝔼 ε : Fin n → ℤˣ, ‖F ε‖) := by
  intro F w z
  have hF_mem : ∀ ε, F ε ∈ haarLevelSubspace N := fun ε ↦
    Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ ↦ units_smul_mem_submodule _ (ε j) (hx j))
      (haarSpan_le_haarLevelSubspace h𝒜 (hy ε))
  have hw_mem : w ∈ haarLevelSubspace N := rademacherWeight_mem_haarLevelSubspace hF_mem η
  have hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t := rademacherWeight_ae_pos hF_mem hη
  have hPF : ∀ ε : Fin n → ℤˣ, weightedHaarProj N 𝒜 w (F ε) = ∑ j : Fin n, ε j • z j := fun ε ↦ by
    dsimp [F, z]
    rw [map_add, weightedHaarProj_eq_zero_of_mem_haarSpan h𝒜 w (hy ε), add_zero, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_units_smul_linear (weightedHaarProj N 𝒜 w) (ε j) (x j)
  have hcard_pos : 0 < Fintype.card (Fin n → ℤˣ) := by
    have hcard_z : Fintype.card ℤˣ = 2 := by
      rw [Fintype.card, TauCeti.univ_units_int]; decide
    rw [Fintype.card_fun, Fintype.card_fin, hcard_z]
    exact lt_of_lt_of_le (Nat.zero_lt_of_lt hn) Nat.lt_two_pow_self.le
  have hne_cube : Nonempty (Fin n → ℤˣ) := Fintype.card_pos_iff.mp hcard_pos
  have hmix := @weighted_haar_projection_mixed_norm_fintype (Fin n → ℤˣ) _ hne_cube
    N 𝒜 h𝒜 w hw_mem hw_pos F hF_mem
  simp_rw [hPF] at hmix
  refine hmix.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let avgF : ℝ → ℝ := fun t ↦ 𝔼 ε : Fin n → ℤˣ, |(F ε : ℝ → ℝ) t|
  have havgF_int : Integrable avgF unitIntervalMeasure := by
    dsimp [avgF]; simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (integrable_finsetSum Finset.univ fun ε _ ↦ (L1.integrable_coeFn (F ε)).norm).const_mul _
  have havgF_eq : ∫ t, avgF t ∂unitIntervalMeasure = 𝔼 ε : Fin n → ℤˣ, ‖F ε‖ := by
    have hw_int := integral_rademacherWeight_eq F η
    rw [integral_congr_ae (coeFn_rademacherWeight_ae_eq F η),
      integral_add havgF_int (integrable_const η), integral_const, probReal_univ, one_smul]
      at hw_int
    linarith
  have hae_le : ∀ᵐ t ∂unitIntervalMeasure,
      0 ≤ avgF t ^ 2 / w t ∧ avgF t ^ 2 / w t ≤ avgF t := by
    filter_upwards [coeFn_rademacherWeight_ae_eq F η] with t hwt
    have havg_nn : 0 ≤ avgF t := expect_nonneg fun _ _ ↦ abs_nonneg _
    have hwt_pos : 0 < w t := by rw [hwt]; linarith
    refine ⟨div_nonneg (sq_nonneg _) hwt_pos.le, ?_⟩
    rw [div_le_iff₀ hwt_pos, sq]
    exact mul_le_mul_of_nonneg_left (by rw [hwt]; linarith) havg_nn
  have hquot_asm : AEStronglyMeasurable (fun t ↦ avgF t ^ 2 / w t) unitIntervalMeasure := by
    let avgRep : ℝ → ℝ := fun t ↦ 𝔼 ε : Fin n → ℤˣ, |haarLevelRep N (F ε) t|
    have havgRep_meas : Measurable avgRep := by
      dsimp [avgRep]; simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      exact (Finset.measurable_sum Finset.univ fun ε _ ↦
        continuous_abs.measurable.comp (measurable_haarLevelRep N (F ε))).const_mul _
    refine ((havgRep_meas.pow_const 2).div (measurable_haarLevelRep N w)).aestronglyMeasurable.congr
      ?_
    filter_upwards [ae_all_iff.mpr fun ε : Fin n → ℤˣ ↦ haarLevelRep_ae_eq (hF_mem ε),
      haarLevelRep_ae_eq hw_mem] with t hFt hwt
    dsimp [avgRep, avgF]
    rw [expect_congr rfl fun ε _ ↦ by rw [hFt ε], hwt]
  have hquot_int : Integrable (fun t ↦ avgF t ^ 2 / w t) unitIntervalMeasure :=
    havgF_int.mono' hquot_asm (hae_le.mono fun t ht ↦ by rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  exact (integral_mono_ae hquot_int havgF_int (hae_le.mono fun _ ht ↦ ht.2)).trans_eq havgF_eq

private lemma sq_integral_mul_le {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ t, u t * v t ∂μ) ^ 2 ≤ (∫ t, u t ^ 2 ∂μ) * (∫ t, v t ^ 2 ∂μ) := by
  set P : ℝ := ∫ t, u t ^ 2 ∂μ
  set Q : ℝ := ∫ t, v t ^ 2 ∂μ
  set R : ℝ := ∫ t, u t * v t ∂μ
  have hquad : ∀ s : ℝ, 0 ≤ P - 2 * s * R + s ^ 2 * Q := fun s ↦ by
    have hexp : (fun t ↦ (u t - s * v t) ^ 2) =
        fun t ↦ (u t ^ 2 - (2 * s) * (u t * v t)) + s ^ 2 * v t ^ 2 := by ext t; ring
    have hnn : 0 ≤ ∫ t, (u t - s * v t) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hint_uv : Integrable (fun t ↦ (2 * s) * (u t * v t)) μ :=
      (hu.integrable_mul hv).const_mul (2 * s)
    have hint1 : Integrable (fun t ↦ u t ^ 2 - (2 * s) * (u t * v t)) μ :=
      hu.integrable_sq.sub hint_uv
    have hint2 : Integrable (fun t ↦ s ^ 2 * v t ^ 2) μ :=
      hv.integrable_sq.const_mul (s ^ 2)
    rw [hexp, integral_add hint1 hint2, integral_sub hu.integrable_sq hint_uv,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hQ_nn : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
  · have hR0 : R = 0 := by
      by_contra hR_ne
      have h := hquad ((P + 1) / (2 * R))
      rw [← hQ0, mul_zero, add_zero,
        show 2 * ((P + 1) / (2 * R)) * R = P + 1 by field_simp [hR_ne]] at h
      linarith
    rw [hR0, ← hQ0]; norm_num
  · have h := hquad (R / Q)
    have hsimpl : P - 2 * (R / Q) * R + (R / Q) ^ 2 * Q = P - R ^ 2 / Q := by
      field_simp [hQ_pos.ne']; ring
    rwa [hsimpl, sub_nonneg, div_le_iff₀ hQ_pos] at h

private lemma measurable_abs_haarLevelRep_rpow (N : ℕ) (u : Lp ℝ 1 unitIntervalMeasure) (p : ℝ) :
    Measurable (fun t ↦ |haarLevelRep N u t| ^ p) :=
  (measurable_id.pow_const p).comp (continuous_abs.measurable.comp (measurable_haarLevelRep N u))

private lemma measurable_expect_abs_haarLevelRep_rpow {ι : Type*} [Fintype ι] (N : ℕ)
    (u : ι → Lp ℝ 1 unitIntervalMeasure) (p : ℝ) :
    Measurable (fun t ↦ 𝔼 i : ι, |haarLevelRep N (u i) t| ^ p) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_abs_haarLevelRep_rpow N (u i) p).const_mul _

private lemma exists_bound_expect_abs_haarLevelRep_half {ι : Type*} [Fintype ι]
    (N : ℕ) (u : ι → Lp ℝ 1 unitIntervalMeasure) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, (𝔼 i : ι, |haarLevelRep N (u i) t| ^ (1 / 2 : ℝ)) ≤ M := by
  choose Mi hMi0 hMi using fun i : ι ↦ exists_abs_haarLevelRep_le N (u i)
  refine ⟨𝔼 i : ι, Mi i ^ (1 / 2 : ℝ),
    expect_nonneg fun i _ ↦ Real.rpow_nonneg (hMi0 i) _, fun t ↦ ?_⟩
  exact Finset.expect_le_expect fun i _ ↦
    Real.rpow_le_rpow (abs_nonneg _) (hMi i t) (by positivity)

private lemma integrable_sq_expect_abs_rpow_half {ι : Type*} [Fintype ι] {N : ℕ}
    {u : ι → Lp ℝ 1 unitIntervalMeasure} (hu : ∀ i, u i ∈ haarLevelSubspace N) :
    Integrable (fun t ↦ (𝔼 i : ι, |(u i : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) ^ 2) unitIntervalMeasure := by
  let gRep : ℝ → ℝ := fun t ↦ 𝔼 i : ι, |haarLevelRep N (u i) t| ^ (1 / 2 : ℝ)
  have hgRep_meas : Measurable gRep := measurable_expect_abs_haarLevelRep_rpow N u (1 / 2 : ℝ)
  obtain ⟨Mg, _, hgRep_le⟩ := exists_bound_expect_abs_haarLevelRep_half N u
  have hgRep2_int : Integrable (fun t ↦ gRep t ^ 2) unitIntervalMeasure :=
    (MemLp.of_bound (hgRep_meas.pow_const 2).aestronglyMeasurable (Mg ^ 2)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀
          (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hgRep_le t) 2)
      (p := 1)).integrable le_rfl
  refine hgRep2_int.congr ?_
  filter_upwards [ae_all_iff.mpr fun i : ι ↦ haarLevelRep_ae_eq (hu i)] with t ht
  dsimp [gRep]; congr 1; exact expect_congr rfl fun i _ ↦ by rw [ht i]

/-- Cauchy–Schwarz $L_2([0, 1), \ell_{1/2})$ estimate
$\int (\mathbb{E}_\varepsilon |\sum_{j=1}^n \varepsilon_j z_j|^{1/2})^2 \, dt \le
C_{1/2} \sqrt{A (A + \eta)}$ for $z_j = P_w x_j$ and $A = \mathbb{E}_\varepsilon \|F_\varepsilon\|$.
-/
theorem integral_rademacher_weightedHaarProj_rpow_half_sq_le
    {N n : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N) (hn : 1 ≤ n)
    {x : Fin n → Lp ℝ 1 unitIntervalMeasure} (hx : ∀ j, x j ∈ haarLevelSubspace N)
    {y : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure} (hy : ∀ ε, y ε ∈ haarSpan 𝒜)
    {η : ℝ} (hη : 0 < η) :
    let F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure := fun ε ↦ (∑ j : Fin n, ε j • x j) + y ε
    let w := rademacherWeight F η
    let z : Fin n → Lp ℝ 1 unitIntervalMeasure := fun j ↦ weightedHaarProj N 𝒜 w (x j)
    let A : ℝ := 𝔼 ε : Fin n → ℤˣ, ‖F ε‖
    ∫ t, (𝔼 ε : Fin n → ℤˣ,
        |(∑ j : Fin n, ε j • z j : Lp ℝ 1 unitIntervalMeasure) t| ^ (1 / 2 : ℝ)) ^ 2
        ∂unitIntervalMeasure ≤
      bourgainDavisConst (1 / 2) * √(A * (A + η)) := by
  intro F w z A
  have hF_mem : ∀ ε, F ε ∈ haarLevelSubspace N := fun ε ↦
    Submodule.add_mem _
      (Submodule.sum_mem _ fun j _ ↦ units_smul_mem_submodule _ (ε j) (hx j))
      (haarSpan_le_haarLevelSubspace h𝒜 (hy ε))
  have hw_mem : w ∈ haarLevelSubspace N := rademacherWeight_mem_haarLevelSubspace hF_mem η
  have hw_pos : ∀ᵐ t ∂unitIntervalMeasure, 0 < w t := rademacherWeight_ae_pos hF_mem hη
  have hz_mem : ∀ j, z j ∈ haarLevelSubspace N :=
    fun j ↦ weightedHaarProj_mem_haarLevelSubspace (hx j)
  have hsum_mem : ∀ ε : Fin n → ℤˣ, (∑ j : Fin n, ε j • z j) ∈ haarLevelSubspace N :=
    fun ε ↦ Submodule.sum_mem _ fun j _ ↦ units_smul_mem_submodule _ (ε j) (hz_mem j)
  let g : ℝ → ℝ := fun t ↦ 𝔼 ε : Fin n → ℤˣ,
    |(∑ j : Fin n, ε j • z j : Lp ℝ 1 unitIntervalMeasure) t| ^ (1 / 2 : ℝ)
  let gRep : ℝ → ℝ := fun t ↦ 𝔼 ε : Fin n → ℤˣ,
    |haarLevelRep N (∑ j : Fin n, ε j • z j) t| ^ (1 / 2 : ℝ)
  have hg_ae : gRep =ᵐ[unitIntervalMeasure] g := by
    filter_upwards [ae_all_iff.mpr fun ε : Fin n → ℤˣ ↦ haarLevelRep_ae_eq (hsum_mem ε)] with t ht
    dsimp [gRep, g]; exact expect_congr rfl fun ε _ ↦ by rw [ht ε]
  have hgRep_meas : Measurable gRep :=
    measurable_expect_abs_haarLevelRep_rpow N (fun ε : Fin n → ℤˣ ↦ ∑ j : Fin n, ε j • z j)
      (1 / 2 : ℝ)
  obtain ⟨Mg, _, hgRep_le⟩ :=
    exists_bound_expect_abs_haarLevelRep_half N (fun ε : Fin n → ℤˣ ↦ ∑ j : Fin n, ε j • z j)
  obtain ⟨mw, Mw, hmw_pos, hmw_le⟩ := exists_pos_bounds_haarLevelRep_of_ae_pos hw_mem hw_pos
  let u : ℝ → ℝ := fun t ↦ g t ^ 2 / √(w t)
  let v : ℝ → ℝ := fun t ↦ √(w t)
  have hu_ae : (fun t ↦ gRep t ^ 2 / √(haarLevelRep N w t)) =ᵐ[unitIntervalMeasure] u := by
    filter_upwards [hg_ae, haarLevelRep_ae_eq hw_mem] with t hgt hwt; dsimp [u]; rw [hgt, hwt]
  have hv_ae : (fun t ↦ √(haarLevelRep N w t)) =ᵐ[unitIntervalMeasure] v := by
    filter_upwards [haarLevelRep_ae_eq hw_mem] with t hwt; dsimp [v]; rw [hwt]
  have hu_memLp : MemLp u 2 unitIntervalMeasure := by
    refine (MemLp.of_bound ((hgRep_meas.pow_const 2).div
      (measurable_haarLevelRep N w).sqrt).aestronglyMeasurable (Mg ^ 2 / √mw) ?_).ae_eq hu_ae
    filter_upwards [ae_mem_unitIntervalIco] with t ht
    have hsqrt_pos : 0 < √mw := Real.sqrt_pos.mpr hmw_pos
    have hsqrt_le : √mw ≤ √(haarLevelRep N w t) := Real.sqrt_le_sqrt (hmw_le t ht).1
    dsimp only [Pi.div_apply]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
    have hsq_le : gRep t ^ 2 ≤ Mg ^ 2 := pow_le_pow_left₀
      (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hgRep_le t) 2
    exact (div_le_div_of_nonneg_right hsq_le (hsqrt_pos.trans_le hsqrt_le).le).trans
      (div_le_div_of_nonneg_left (sq_nonneg Mg) hsqrt_pos hsqrt_le)
  have hv_memLp : MemLp v 2 unitIntervalMeasure := by
    refine (MemLp.of_bound (measurable_haarLevelRep N w).sqrt.aestronglyMeasurable (√Mw)
      ?_).ae_eq hv_ae
    filter_upwards [ae_mem_unitIntervalIco] with t ht
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hmw_le t ht).2
  have huv_eq : ∫ t, g t ^ 2 ∂unitIntervalMeasure = ∫ t, u t * v t ∂unitIntervalMeasure :=
    integral_congr_ae (hw_pos.mono fun t hwt ↦
      (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hwt).ne').symm)
  have hu2_eq : ∫ t, u t ^ 2 ∂unitIntervalMeasure =
      ∫ t, g t ^ 4 / w t ∂unitIntervalMeasure :=
    integral_congr_ae (hw_pos.mono fun t hwt ↦ by
      dsimp [u]; rw [div_pow, Real.sq_sqrt hwt.le]; ring)
  have hv2_eq : ∫ t, v t ^ 2 ∂unitIntervalMeasure = ∫ t, w t ∂unitIntervalMeasure :=
    integral_congr_ae (hw_pos.mono fun t hwt ↦ Real.sq_sqrt hwt.le)
  have hcs := sq_integral_mul_le hu_memLp hv_memLp
  rw [← huv_eq, hu2_eq, hv2_eq, integral_rademacherWeight_eq F η] at hcs
  have hbd4 := integral_rademacher_weightedHaarProj_rpow_half_pow_four_div_le h𝒜 hn hx hy hη
  have hA_nn : 0 ≤ A := expect_nonneg fun _ _ ↦ norm_nonneg _
  have hAw_nn : 0 ≤ A + η := by linarith
  have hsq_le : (∫ t, g t ^ 2 ∂unitIntervalMeasure) ^ 2 ≤
      (bourgainDavisConst (1 / 2) * √(A * (A + η))) ^ 2 := by
    calc (∫ t, g t ^ 2 ∂unitIntervalMeasure) ^ 2
        ≤ (∫ t, g t ^ 4 / w t ∂unitIntervalMeasure) * (A + η) := hcs
      _ ≤ (bourgainDavisConst (1 / 2) ^ 2 * A) * (A + η) :=
          mul_le_mul_of_nonneg_right hbd4 hAw_nn
      _ = (bourgainDavisConst (1 / 2) * √(A * (A + η))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hA_nn hAw_nn)]; ring
  exact le_of_sq_le_sq hsq_le
    (mul_nonneg bourgainDavisConst_half_pos.le (Real.sqrt_nonneg _))

private lemma integral_sum_dyadicAtom_indicator (M : ℕ) (val : Fin (2 ^ M) → ℝ) :
    ∫ t, (∑ m : Fin (2 ^ M), (dyadicAtom M m).indicator (fun _ ↦ val m) t)
        ∂unitIntervalMeasure =
      ∑ m : Fin (2 ^ M), ((1 : ℝ) / (2 : ℝ) ^ M) * val m := by
  rw [integral_finsetSum Finset.univ fun m _ ↦
    (integrable_const _).indicator (measurableSet_dyadicAtom M m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator (measurableSet_dyadicAtom M m), setIntegral_const, smul_eq_mul,
    unitIntervalMeasure_real_dyadicAtom]

private lemma ae_eq_sqrt_sum_sq_dyadicAtom {N n : ℕ} {z : Fin n → Lp ℝ 1 unitIntervalMeasure}
    (hz : ∀ j, z j ∈ haarLevelSubspace N) :
    (fun t ↦ √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2)) =ᵐ[unitIntervalMeasure]
      fun t ↦ ∑ m : Fin (2 ^ (N + 1)), (dyadicAtom (N + 1) m).indicator
        (fun _ ↦ √(∑ j : Fin n, ((dyadicStepEquiv N).symm ⟨z j, hz j⟩ m) ^ 2)) t := by
  filter_upwards [ae_all_iff.mpr fun j : Fin n ↦ haarLevelRep_ae_eq (hz j)] with t hzt
  by_cases htI : t ∈ unitIntervalIco
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ htI)
    rw [Finset.sum_eq_single m
      (fun i _ him ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne him.symm) hm) _)
      (fun h ↦ (h (Finset.mem_univ m)).elim), Set.indicator_of_mem hm]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hzt j, sq_abs, haarLevelRep_of_mem_dyadicAtom N (z j) hm]; rfl
  · have hzero : ∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [← hzt j, haarLevelRep_of_notMem_unitIntervalIco N (z j) htI, abs_zero, sq, mul_zero]
    rw [hzero, Real.sqrt_zero]
    exact (Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem
      (fun hm ↦ htI (dyadicAtom_subset_unitIntervalIco (N + 1) m hm)) _).symm

/-- Minkowski's integral inequality for finite families in $L_1^N$:
$(\sum_{j=1}^n \|z_j\|_{L_1}^2)^{1/2} \le \int (\sum_{j=1}^n |z_j(t)|^2)^{1/2} \, dt$. -/
theorem sqrt_sum_norm_sq_le_integral_sqrt_sum_sq
    {N n : ℕ} {z : Fin n → Lp ℝ 1 unitIntervalMeasure}
    (hz : ∀ j, z j ∈ haarLevelSubspace N) :
    √(∑ j : Fin n, ‖z j‖ ^ 2) ≤
      ∫ t, √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2) ∂unitIntervalMeasure := by
  let δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (N + 1)
  have hδ_pos : 0 < δ := by positivity
  let c : Fin n → Fin (2 ^ (N + 1)) → ℝ := fun j m ↦ (dyadicStepEquiv N).symm ⟨z j, hz j⟩ m
  have hnorm_eq : ∀ j : Fin n, ‖z j‖ = ∑ m : Fin (2 ^ (N + 1)), δ * |c j m| := fun j ↦ by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun t ↦ ‖(z j : ℝ → ℝ) t‖) =ᵐ[unitIntervalMeasure]
        fun t ↦ ∑ m : Fin (2 ^ (N + 1)),
          (dyadicAtom (N + 1) m).indicator (fun _ ↦ |c j m|) t := by
      filter_upwards [haarLevelRep_ae_eq (hz j)] with t ht
      rw [Real.norm_eq_abs, ← ht]
      by_cases htI : t ∈ unitIntervalIco
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_dyadicAtom (N + 1) ▸ htI)
        rw [haarLevelRep_of_mem_dyadicAtom N (z j) hm,
          Finset.sum_eq_single m
            (fun i _ him ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (disjoint_dyadicAtom_of_ne him.symm) hm) _)
            (fun h ↦ (h (Finset.mem_univ m)).elim), Set.indicator_of_mem hm]; rfl
      · rw [haarLevelRep_of_notMem_unitIntervalIco N (z j) htI, abs_zero]
        exact (Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem
          (fun hm ↦ htI (dyadicAtom_subset_unitIntervalIco (N + 1) m hm)) _).symm
    rw [integral_congr_ae hae, integral_sum_dyadicAtom_indicator]
  have hrhs_eq : ∫ t, √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2) ∂unitIntervalMeasure =
      ∑ m : Fin (2 ^ (N + 1)), δ * √(∑ j : Fin n, (c j m) ^ 2) := by
    rw [integral_congr_ae (ae_eq_sqrt_sum_sq_dyadicAtom hz), integral_sum_dyadicAtom_indicator]
  let v : Fin (2 ^ (N + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun m ↦ WithLp.toLp 2 (fun j : Fin n ↦ δ * |c j m|)
  have hvm_norm : ∀ m : Fin (2 ^ (N + 1)), ‖v m‖ = δ * √(∑ j : Fin n, (c j m) ^ 2) := fun m ↦ by
    have hsq : ‖v m‖ ^ 2 = δ ^ 2 * ∑ j : Fin n, (c j m) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [v, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    rw [← Real.sqrt_sq (norm_nonneg (v m)), hsq, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ_pos.le]
  have hvsum_norm : ‖∑ m : Fin (2 ^ (N + 1)), v m‖ = √(∑ j : Fin n, ‖z j‖ ^ 2) := by
    have hsq : ‖∑ m : Fin (2 ^ (N + 1)), v m‖ ^ 2 = ∑ j : Fin n, ‖z j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord : (WithLp.ofLp (∑ m : Fin (2 ^ (N + 1)), v m)) j = ‖z j‖ := by
        rw [WithLp.ofLp_sum, Finset.sum_apply, hnorm_eq j]
      rw [hcoord, Real.norm_of_nonneg (norm_nonneg _)]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [← hvsum_norm, hrhs_eq]
  simpa only [hvm_norm] using norm_sum_le (Finset.univ : Finset (Fin (2 ^ (N + 1)))) v

/-- Explicit-constant uniform cotype-$2$ estimate on finite-level Haar quotients
$L_1^N / \mathrm{span}\{h_I : I \in \mathcal{A}\}$: for every $N \ge 0$,
$\mathcal{A} \subseteq \mathcal{D}_N$, $n \ge 1$, and $x_1, \ldots, x_n \in L_1^N$,
$(\sum_{j=1}^n \|x_j + Y\|_{L_1/Y}^2)^{1/2} \le
\mathrm{haarQuotientCotypeConst} \cdot \mathbb{E}_\varepsilon
\|\sum_{j=1}^n \varepsilon_j x_j + Y\|_{L_1/Y}$. -/
theorem haar_quotient_finite_cotype_two_explicit
    {N : ℕ} {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervalsUpTo N)
    {n : ℕ} (hn : 1 ≤ n) {x : Fin n → Lp ℝ 1 unitIntervalMeasure}
    (hx : ∀ j, x j ∈ haarLevelSubspace N) :
    √(∑ j : Fin n, ‖Submodule.Quotient.mk (p := haarSpan 𝒜) (x j)‖ ^ 2) ≤
      haarQuotientCotypeConst *
        (𝔼 ε : Fin n → ℤˣ,
          ‖Submodule.Quotient.mk (p := haarSpan 𝒜) (∑ j : Fin n, ε j • x j)‖) := by
  let Y := haarSpan 𝒜
  let R₁ : ℝ := 𝔼 ε : Fin n → ℤˣ, ‖Submodule.Quotient.mk (p := Y) (∑ j : Fin n, ε j • x j)‖
  have hR₁_nn : 0 ≤ R₁ := expect_nonneg fun _ _ ↦ norm_nonneg _
  refine le_of_forall_pos_le_add fun ξ hξ ↦ ?_
  have hC_pos : 0 < haarQuotientCotypeConst := haarQuotientCotypeConst_pos
  let η : ℝ := ξ / (2 * haarQuotientCotypeConst)
  have hη : 0 < η := div_pos hξ (by positivity)
  choose F₀ hF₀_mk hF₀_lt using fun ε : Fin n → ℤˣ ↦
    Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := Y) (∑ j : Fin n, ε j • x j)) hη
  let y : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure := fun ε ↦ F₀ ε - ∑ j : Fin n, ε j • x j
  have hy_mem : ∀ ε : Fin n → ℤˣ, y ε ∈ haarSpan 𝒜 :=
    fun ε ↦ (Submodule.Quotient.eq Y).mp (hF₀_mk ε)
  let F : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure := fun ε ↦ (∑ j : Fin n, ε j • x j) + y ε
  let w := rademacherWeight F η
  let z : Fin n → Lp ℝ 1 unitIntervalMeasure := fun j ↦ weightedHaarProj N 𝒜 w (x j)
  have hz_mem : ∀ j, z j ∈ haarLevelSubspace N :=
    fun j ↦ weightedHaarProj_mem_haarLevelSubspace (hx j)
  have hquot_le_z : √(∑ j : Fin n, ‖Submodule.Quotient.mk (p := Y) (x j)‖ ^ 2) ≤
      √(∑ j : Fin n, ‖z j‖ ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    have hmk_eq : Submodule.Quotient.mk (p := Y) (z j) = Submodule.Quotient.mk (p := Y) (x j) :=
      (Submodule.Quotient.eq Y).mpr (weightedHaarProj_sub_self_mem_haarSpan N 𝒜 w (x j))
    rw [← hmk_eq]; exact Submodule.Quotient.norm_mk_le Y (z j)
  have hmink := sqrt_sum_norm_sq_le_integral_sqrt_sum_sq hz_mem
  let g : ℝ → ℝ := fun t ↦ 𝔼 ε : Fin n → ℤˣ,
    |(∑ j : Fin n, ε j • z j : Lp ℝ 1 unitIntervalMeasure) t| ^ (1 / 2 : ℝ)
  have hsum_mem : ∀ ε : Fin n → ℤˣ, (∑ j : Fin n, ε j • z j) ∈ haarLevelSubspace N :=
    fun ε ↦ Submodule.sum_mem _ fun j _ ↦ units_smul_mem_submodule _ (ε j) (hz_mem j)
  have hlhs_int : Integrable (fun t ↦ √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2))
      unitIntervalMeasure :=
    (integrable_finsetSum Finset.univ fun m _ ↦
      (integrable_const _).indicator (measurableSet_dyadicAtom (N + 1) m)).congr
      (ae_eq_sqrt_sum_sq_dyadicAtom hz_mem).symm
  have hg2_int : Integrable (fun t ↦ g t ^ 2) unitIntervalMeasure :=
    integrable_sq_expect_abs_rpow_half hsum_mem
  have hkhin : ∫ t, √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2) ∂unitIntervalMeasure ≤
      2 * √2 * ∫ t, g t ^ 2 ∂unitIntervalMeasure := by
    rw [← integral_const_mul]
    refine integral_mono_ae hlhs_int (hg2_int.const_mul (2 * √2)) ?_
    filter_upwards [ae_all_iff.mpr fun ε : Fin n → ℤˣ ↦ coeFn_sum_units_smul_Lp ε z] with t ht
    have hpt := NormedSpace.sqrt_sum_sq_le_two_mul_sqrt_two_mul_sq_expect_rpow_half
      (fun j : Fin n ↦ (z j : ℝ → ℝ) t)
    have hlhs_pt : √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2) =
        √(∑ j : Fin n, ((z j : ℝ → ℝ) t) ^ 2) := by simp_rw [sq_abs]
    have hrhs_pt : (𝔼 ε : Fin n → ℤˣ, |∑ j : Fin n, ε j • (z j : ℝ → ℝ) t| ^ (1 / 2 : ℝ)) =
        g t := expect_congr rfl fun ε _ ↦ by rw [← ht ε]
    rw [hlhs_pt, ← hrhs_pt]; exact hpt
  have hcs := integral_rademacher_weightedHaarProj_rpow_half_sq_le h𝒜 hn hx hy_mem hη
  let A : ℝ := 𝔼 ε : Fin n → ℤˣ, ‖F ε‖
  have hA_nn : 0 ≤ A := expect_nonneg fun _ _ ↦ norm_nonneg _
  have hA_le : A ≤ R₁ + η := by
    calc (𝔼 ε : Fin n → ℤˣ, ‖F ε‖)
        ≤ 𝔼 ε : Fin n → ℤˣ,
            (‖Submodule.Quotient.mk (p := Y) (∑ j : Fin n, ε j • x j)‖ + η) :=
          Finset.expect_le_expect fun ε _ ↦ by
            dsimp [F, y]; rw [add_sub_cancel]; exact (hF₀_lt ε).le
      _ = R₁ + η := by
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have hsqrt_le : √(A * (A + η)) ≤ R₁ + 2 * η :=
    (Real.sqrt_le_sqrt (by nlinarith : A * (A + η) ≤ (R₁ + 2 * η) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  calc √(∑ j : Fin n, ‖Submodule.Quotient.mk (p := Y) (x j)‖ ^ 2)
      ≤ √(∑ j : Fin n, ‖z j‖ ^ 2) := hquot_le_z
    _ ≤ ∫ t, √(∑ j : Fin n, |(z j : ℝ → ℝ) t| ^ 2) ∂unitIntervalMeasure := hmink
    _ ≤ 2 * √2 * ∫ t, g t ^ 2 ∂unitIntervalMeasure := hkhin
    _ ≤ 2 * √2 * (bourgainDavisConst (1 / 2) * √(A * (A + η))) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = haarQuotientCotypeConst * √(A * (A + η)) := by rw [haarQuotientCotypeConst_def]; ring
    _ ≤ haarQuotientCotypeConst * (R₁ + 2 * η) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le
    _ = haarQuotientCotypeConst * R₁ + ξ := by dsimp [η]; field_simp [hC_pos.ne']

/-- Uniform cotype-$2$ inequality for finite-level Haar quotients: there exists an absolute
constant $C$ such that for every $N \ge 0$, every $\mathcal{A} \subseteq \mathcal{D}_N$, every
$n \ge 1$, and all $x_1, \ldots, x_n \in L_1^N$,
$(\sum_{j=1}^n \|x_j + Y\|_{L_1/Y}^2)^{1/2} \le
C \, \mathbb{E}_\varepsilon \|\sum_{j=1}^n \varepsilon_j x_j + Y\|_{L_1/Y}$, where
$Y = \mathrm{span}\{h_I : I \in \mathcal{A}\}$. -/
theorem haar_quotient_finite_cotype_two :
    ∃ C : ℝ, ∀ (N : ℕ) (𝒜 : Set (Set ℝ)), 𝒜 ⊆ dyadicIntervalsUpTo N →
      ∀ (n : ℕ), 1 ≤ n → ∀ (x : Fin n → Lp ℝ 1 unitIntervalMeasure),
        (∀ j, x j ∈ haarLevelSubspace N) →
        √(∑ j : Fin n, ‖Submodule.Quotient.mk (p := haarSpan 𝒜) (x j)‖ ^ 2) ≤
          C * (𝔼 ε : Fin n → ℤˣ,
            ‖Submodule.Quotient.mk (p := haarSpan 𝒜) (∑ j : Fin n, ε j • x j)‖) :=
  ⟨haarQuotientCotypeConst, fun _ _ h𝒜 _ hn _ hx ↦
    haar_quotient_finite_cotype_two_explicit h𝒜 hn hx⟩

/-! ### 3. Density Passage to $L_1([0, 1)) / \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ -/

/-- `haarClosedSpan 𝒜` is a closed subspace of $L_1([0, 1))$, endowing the quotient
$L_1([0, 1)) / \mathrm{haarClosedSpan}\,\mathcal{A}$ with its canonical `NormedAddCommGroup`
Banach space structure. -/
instance instIsClosedHaarClosedSpan (𝒜 : Set (Set ℝ)) :
    IsClosed (haarClosedSpan 𝒜 : Set (Lp ℝ 1 unitIntervalMeasure)) :=
  isClosed_haarClosedSpan 𝒜

private lemma exists_mem_haarSpan_inter_dyadicIntervalsUpTo
    {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervals)
    {z : Lp ℝ 1 unitIntervalMeasure} (hz : z ∈ haarSpan 𝒜) :
    ∃ M : ℕ, z ∈ haarSpan (𝒜 ∩ dyadicIntervalsUpTo M) := by
  rw [haarSpan_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨I, hI𝒜, rfl⟩ := hx
    obtain ⟨M, j, rfl⟩ := mem_dyadicIntervals_iff_exists_dyadicAtom.mp (h𝒜 hI𝒜)
    exact ⟨M, haarLp_mem_haarSpan
      ⟨hI𝒜, mem_dyadicIntervalsUpTo_iff_exists_dyadicAtom.mpr ⟨M, le_rfl, j, rfl⟩⟩⟩
  | zero => exact ⟨0, (haarSpan _).zero_mem⟩
  | add _ _ _ _ ihu ihv =>
    obtain ⟨M₁, h₁⟩ := ihu; obtain ⟨M₂, h₂⟩ := ihv
    exact ⟨max M₁ M₂, Submodule.add_mem _
      (haarSpan_mono (Set.inter_subset_inter_right 𝒜
        (dyadicIntervalsUpTo_mono (le_max_left M₁ M₂))) h₁)
      (haarSpan_mono (Set.inter_subset_inter_right 𝒜
        (dyadicIntervalsUpTo_mono (le_max_right M₁ M₂))) h₂)⟩
  | smul r _ _ ihu =>
    obtain ⟨M, h⟩ := ihu; exact ⟨M, Submodule.smul_mem _ r h⟩

private lemma norm_quotient_mk_le_of_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Submodule ℝ E} (hUV : U ≤ V) (v : E) :
    ‖Submodule.Quotient.mk (p := V) v‖ ≤ ‖Submodule.Quotient.mk (p := U) v‖ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨u, hu_mk, hu_lt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := U) v) hδ
  have hmkV : Submodule.Quotient.mk (p := V) u = Submodule.Quotient.mk (p := V) v :=
    (Submodule.Quotient.eq V).mpr (hUV ((Submodule.Quotient.eq U).mp hu_mk))
  rw [← hmkV]; exact (Submodule.Quotient.norm_mk_le V u).trans hu_lt.le

private lemma norm_quotient_single_perturbation {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U V : Submodule ℝ E} (hUV : U ≤ V) {q : E ⧸ V} {f x' : E}
    (hf : Submodule.Quotient.mk (p := V) f = q) {δ : ℝ} (hdist : ‖f - x'‖ < δ) :
    ‖q‖ ≤ ‖Submodule.Quotient.mk (p := U) x'‖ + δ := by
  have hmk_add : V.mkQ f = V.mkQ x' + V.mkQ (f - x') := by rw [← map_add, add_sub_cancel]
  have htri : ‖q‖ ≤ ‖V.mkQ x'‖ + ‖V.mkQ (f - x')‖ := by
    rw [← hf, show Submodule.Quotient.mk (p := V) f = V.mkQ f from rfl, hmk_add]
    exact norm_add_le _ _
  have h1 : ‖V.mkQ x'‖ ≤ ‖Submodule.Quotient.mk (p := U) x'‖ := norm_quotient_mk_le_of_le hUV x'
  have h2 : ‖V.mkQ (f - x')‖ ≤ ‖f - x'‖ := Submodule.Quotient.norm_mk_le V (f - x')
  linarith [hdist.le]

private lemma sqrt_sum_sq_le_add_sqrt_mul {n : ℕ} {a b : Fin n → ℝ} {δ : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hδ : 0 ≤ δ) (hle : ∀ j, a j ≤ b j + δ) :
    √(∑ j : Fin n, a j ^ 2) ≤ √(∑ j : Fin n, b j ^ 2) + √(n : ℝ) * δ := by
  let ua : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  let ub : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  let ud : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ δ)
  have hua : ‖ua‖ = √(∑ j : Fin n, a j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ua), PiLp.norm_sq_eq_of_L2]; simp [ua, Real.norm_eq_abs, sq_abs]
  have hub : ‖ub‖ = √(∑ j : Fin n, b j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ub), PiLp.norm_sq_eq_of_L2]; simp [ub, Real.norm_eq_abs, sq_abs]
  have hud : ‖ud‖ = √(n : ℝ) * δ := by
    have hsq : ‖ud‖ ^ 2 = (n : ℝ) * δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [ud, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg ud), hsq, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
  have hle_add : ‖ua‖ ≤ ‖ub + ud‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [ua, ub, ud, WithLp.ofLp_add, Pi.add_apply]
    rw [Real.norm_of_nonneg (ha j), Real.norm_of_nonneg (add_nonneg (hb j) hδ)]
    exact pow_le_pow_left₀ (ha j) (hle j) 2
  calc √(∑ j : Fin n, a j ^ 2) = ‖ua‖ := hua.symm
    _ ≤ ‖ub + ud‖ := hle_add
    _ ≤ ‖ub‖ + ‖ud‖ := norm_add_le ub ud
    _ = √(∑ j : Fin n, b j ^ 2) + √(n : ℝ) * δ := by rw [hub, hud]

private lemma norm_quotient_sum_perturbation {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U V : Submodule ℝ E} {n : ℕ} {q : Fin n → E ⧸ V}
    {f x' : Fin n → E} (hf_mk : ∀ j, Submodule.Quotient.mk (p := V) (f j) = q j)
    {δ : ℝ} (hdist : ∀ j, ‖f j - x' j‖ < δ) (ε : Fin n → ℤˣ) {w z : E}
    (hw_lt : ‖w‖ < ‖Submodule.Quotient.mk (p := V) (∑ j : Fin n, ε j • x' j)‖ + δ)
    (hz_mem : z ∈ U)
    (hz_lt : ‖(w - ∑ j : Fin n, ε j • x' j) - z‖ < δ) :
    ‖Submodule.Quotient.mk (p := U) (∑ j : Fin n, ε j • x' j)‖ ≤
      ‖∑ j : Fin n, ε j • q j‖ + ((n : ℝ) + 2) * δ := by
  set s' : E := ∑ j : Fin n, ε j • x' j
  set s : E := ∑ j : Fin n, ε j • f j
  have hmk_z : Submodule.Quotient.mk (p := U) (s' + z) = Submodule.Quotient.mk (p := U) s' :=
    (Submodule.Quotient.eq U).mpr (by simpa using hz_mem)
  have hstep1 : ‖Submodule.Quotient.mk (p := U) s'‖ ≤
      ‖Submodule.Quotient.mk (p := V) s'‖ + 2 * δ := by
    calc ‖Submodule.Quotient.mk (p := U) s'‖
        = ‖Submodule.Quotient.mk (p := U) (s' + z)‖ := congrArg norm hmk_z.symm
      _ ≤ ‖s' + z‖ := Submodule.Quotient.norm_mk_le U _
      _ = ‖w - ((w - s') - z)‖ := by congr 1; abel
      _ ≤ ‖w‖ + ‖(w - s') - z‖ := norm_sub_le _ _
      _ ≤ (‖Submodule.Quotient.mk (p := V) s'‖ + δ) + δ := add_le_add hw_lt.le hz_lt.le
      _ = ‖Submodule.Quotient.mk (p := V) s'‖ + 2 * δ := by ring
  have hmk_s : V.mkQ s = ∑ j : Fin n, ε j • q j := by
    rw [show s = ∑ j : Fin n, ε j • f j from rfl, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_units_smul_linear V.mkQ (ε j) (f j)]
    exact congrArg (ε j • ·) (hf_mk j)
  have hdiff_le : ‖s' - s‖ ≤ (n : ℝ) * δ := by
    have hsum_sub : s' - s = ∑ j : Fin n, ε j • (x' j - f j) := by
      dsimp [s', s]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Int.units_eq_one_or (ε j) with h | h <;> simp [h, Units.smul_def]; abel
    rw [hsum_sub]
    calc ‖∑ j : Fin n, ε j • (x' j - f j)‖
        ≤ ∑ j : Fin n, ‖ε j • (x' j - f j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, δ := Finset.sum_le_sum fun j _ ↦ by
          have hsm : ‖ε j • (x' j - f j)‖ = ‖f j - x' j‖ := by
            rcases Int.units_eq_one_or (ε j) with h | h <;>
              simp [h, Units.smul_def, norm_sub_rev]
          rw [hsm]; exact (hdist j).le
      _ = (n : ℝ) * δ := by simp
  have hs'_mk : V.mkQ s' = V.mkQ s + V.mkQ (s' - s) := by rw [← map_add, add_sub_cancel]
  have htri_s : ‖Submodule.Quotient.mk (p := V) s'‖ ≤ ‖V.mkQ s‖ + ‖V.mkQ (s' - s)‖ := by
    rw [show Submodule.Quotient.mk (p := V) s' = V.mkQ s' from rfl, hs'_mk]
    exact norm_add_le _ _
  have hnorm_s : ‖V.mkQ s‖ = ‖∑ j : Fin n, ε j • q j‖ := congrArg norm hmk_s
  have hmk_diff : ‖V.mkQ (s' - s)‖ ≤ ‖s' - s‖ := Submodule.Quotient.norm_mk_le V (s' - s)
  linarith

/-- Uniform-constant Rademacher cotype $2$ for quotients of $L_1([0, 1))$ by arbitrary closed Haar
subsequence spans: for every $\mathcal{A} \subseteq \mathcal{D}$,
$L_1([0, 1)) / \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ has cotype $2$ with constant
`Real.toNNReal haarQuotientCotypeConst`. -/
theorem haar_quotient_hasCotype_two_uniform {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervals) :
    TauCeti.HasCotype ((Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan 𝒜) 2
      (Real.toNNReal haarQuotientCotypeConst) := by
  refine NormedSpace.hasCotype_of_rademacherMoment_one fun n q ↦ ?_
  rw [Real.coe_toNNReal _ haarQuotientCotypeConst_pos.le]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hlhs : ‖WithLp.toLp 2 q‖ = 0 :=
      sq_eq_zero_iff.mp (by simp [PiLp.norm_sq_eq_of_L2])
    have hrhs : 0 ≤ haarQuotientCotypeConst * TauCeti.rademacherMomentKhintchine 1 q := by
      rw [TauCeti.rademacherMoment_def_khintchine]
      exact mul_nonneg haarQuotientCotypeConst_pos.le
        (Real.rpow_nonneg (expect_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    linarith
  · have hn : 1 ≤ n := hn_pos
    rw [← Real.sqrt_sq (PiLp.norm_nonneg' (WithLp.toLp 2 q)), PiLp.norm_sq_eq_of_L2,
      TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one,
      expect_congr rfl fun _ _ ↦ Real.rpow_one _]
    choose f hf_mk using fun j : Fin n ↦
      Submodule.Quotient.mk_surjective (haarClosedSpan 𝒜) (q j)
    refine le_of_forall_pos_le_add fun ξ hξ ↦ ?_
    let K : ℝ := haarQuotientCotypeConst * ((n : ℝ) + 2) + √(n : ℝ)
    have hK_pos : 0 < K := add_pos_of_pos_of_nonneg
      (mul_pos haarQuotientCotypeConst_pos (by positivity)) (Real.sqrt_nonneg _)
    let δ : ℝ := ξ / K
    have hδ : 0 < δ := div_pos hξ hK_pos
    choose Nfn x' hx'_mem hx'_dist using fun j : Fin n ↦
      exists_mem_haarLevelSubspace_norm_sub_lt (f j) hδ
    let S' : (Fin n → ℤˣ) → Lp ℝ 1 unitIntervalMeasure := fun ε ↦ ∑ j : Fin n, ε j • x' j
    choose wε hwε_mk hwε_lt using fun ε : Fin n → ℤˣ ↦
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk (p := haarClosedSpan 𝒜) (S' ε)) hδ
    have hex_z : ∀ ε : Fin n → ℤˣ, ∃ zε ∈ haarSpan 𝒜, ‖(wε ε - S' ε) - zε‖ < δ := fun ε ↦ by
      have hcl : wε ε - S' ε ∈ closure (haarSpan 𝒜 : Set _) := by
        rw [← (haarSpan 𝒜).topologicalClosure_coe, ← haarClosedSpan_def]
        exact (Submodule.Quotient.eq (haarClosedSpan 𝒜)).mp (hwε_mk ε)
      obtain ⟨zε, hzε_mem, hzε_dist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
      exact ⟨zε, hzε_mem, by rwa [dist_eq_norm] at hzε_dist⟩
    choose zε hzε_span hzε_lt using hex_z
    choose Mε hMε using fun ε : Fin n → ℤˣ ↦
      exists_mem_haarSpan_inter_dyadicIntervalsUpTo h𝒜 (hzε_span ε)
    let M : ℕ := max (Finset.univ.sup Nfn) (Finset.univ.sup Mε)
    let 𝒜_M : Set (Set ℝ) := 𝒜 ∩ dyadicIntervalsUpTo M
    have hx'_M : ∀ j : Fin n, x' j ∈ haarLevelSubspace M := fun j ↦
      haarLevelSubspace_mono ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_left _ _))
        (hx'_mem j)
    have hzε_M : ∀ ε : Fin n → ℤˣ, zε ε ∈ haarSpan 𝒜_M := fun ε ↦
      haarSpan_mono (Set.inter_subset_inter_right 𝒜 (dyadicIntervalsUpTo_mono
        ((Finset.le_sup (Finset.mem_univ ε)).trans (le_max_right _ _)))) (hMε ε)
    have hfin := haar_quotient_finite_cotype_two_explicit (𝒜 := 𝒜_M) Set.inter_subset_right hn
      hx'_M
    have hspan_le : haarSpan 𝒜_M ≤ haarClosedSpan 𝒜 :=
      (haarSpan_mono Set.inter_subset_left).trans (le_haarClosedSpan 𝒜)
    have hlhs_pert : √(∑ j : Fin n, ‖q j‖ ^ 2) ≤
        √(∑ j : Fin n, ‖Submodule.Quotient.mk (p := haarSpan 𝒜_M) (x' j)‖ ^ 2) + √(n : ℝ) * δ :=
      sqrt_sum_sq_le_add_sqrt_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hδ.le fun j ↦
        norm_quotient_single_perturbation hspan_le (hf_mk j) (hx'_dist j)
    have hrhs_exp : (𝔼 ε : Fin n → ℤˣ,
          ‖Submodule.Quotient.mk (p := haarSpan 𝒜_M) (S' ε)‖) ≤
        (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + ((n : ℝ) + 2) * δ := by
      calc (𝔼 ε : Fin n → ℤˣ, ‖Submodule.Quotient.mk (p := haarSpan 𝒜_M) (S' ε)‖)
          ≤ 𝔼 ε : Fin n → ℤˣ, (‖∑ j : Fin n, ε j • q j‖ + ((n : ℝ) + 2) * δ) :=
            Finset.expect_le_expect fun ε _ ↦
              norm_quotient_sum_perturbation hf_mk hx'_dist ε (hwε_lt ε) (hzε_M ε) (hzε_lt ε)
        _ = (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + ((n : ℝ) + 2) * δ := by
            rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    have hmul_exp := mul_le_mul_of_nonneg_left hrhs_exp haarQuotientCotypeConst_pos.le
    have hKδ : haarQuotientCotypeConst *
          ((𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + ((n : ℝ) + 2) * δ) + √(n : ℝ) * δ =
        haarQuotientCotypeConst * (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + ξ := by
      calc haarQuotientCotypeConst *
            ((𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + ((n : ℝ) + 2) * δ) + √(n : ℝ) * δ
          = haarQuotientCotypeConst * (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + K * δ := by
              dsimp [K]; ring
        _ = haarQuotientCotypeConst * (𝔼 ε : Fin n → ℤˣ, ‖∑ j : Fin n, ε j • q j‖) + ξ := by
              dsimp [δ]; rw [mul_div_cancel₀ _ hK_pos.ne']
    linarith [hlhs_pert, hfin, hmul_exp, hKδ]

/-- For every subcollection $\mathcal{A} \subseteq \mathcal{D}$ of the dyadic intervals in
$[0, 1)$, the quotient Banach space $L_1([0, 1)) / Y$ by the closed linear span
$Y = \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ has Rademacher cotype $2$. -/
theorem haar_quotient_hasCotype_two {𝒜 : Set (Set ℝ)} (h𝒜 : 𝒜 ⊆ dyadicIntervals) :
    ∃ C : ℝ≥0, TauCeti.HasCotype ((Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan 𝒜) 2 C :=
  ⟨Real.toNNReal haarQuotientCotypeConst, haar_quotient_hasCotype_two_uniform h𝒜⟩

/-! ### 4. Infinite-Dimensional Intended-Domain Witness (`evenLevelDyadicIntervals`) -/

/-- The subcollection of dyadic subintervals of $[0, 1)$ occurring at even dyadic levels $2k$
($k \in \mathbb{N}$). -/
def evenLevelDyadicIntervals : Set (Set ℝ) :=
  {I | ∃ (k : ℕ) (j : Fin (2 ^ (2 * k))), I = dyadicAtom (2 * k) j}

/-- Definitional formula for `evenLevelDyadicIntervals`. -/
theorem evenLevelDyadicIntervals_def :
    evenLevelDyadicIntervals =
      {I | ∃ (k : ℕ) (j : Fin (2 ^ (2 * k))), I = dyadicAtom (2 * k) j} := by rfl

/-- Characterization of membership in `evenLevelDyadicIntervals`. -/
@[simp, grind =]
theorem mem_evenLevelDyadicIntervals_iff {I : Set ℝ} :
    I ∈ evenLevelDyadicIntervals ↔
      ∃ (k : ℕ) (j : Fin (2 ^ (2 * k))), I = dyadicAtom (2 * k) j := by rfl

/-- Every interval in `evenLevelDyadicIntervals` is a dyadic interval in $[0, 1)$. -/
theorem evenLevelDyadicIntervals_subset_dyadicIntervals :
    evenLevelDyadicIntervals ⊆ dyadicIntervals := by
  rintro _ ⟨k, j, rfl⟩; exact dyadicAtom_mem_dyadicIntervals (2 * k) j

/-- The collection `evenLevelDyadicIntervals` is infinite. -/
theorem infinite_evenLevelDyadicIntervals : evenLevelDyadicIntervals.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ dyadicAtom (2 * k) ⟨0, by positivity⟩)
    (fun k₁ k₂ h ↦ ?_) (fun k ↦ ⟨k, ⟨0, by positivity⟩, rfl⟩)
  have heq := (dyadicAtom_inj h).1; omega

private noncomputable def setIntegralCLM (E : Set ℝ) : Lp ℝ 1 unitIntervalMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in E, f t ∂unitIntervalMeasure
      map_add' := fun f g ↦ by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g)), Pi.add_def,
          integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, smul_eq_mul,
          integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul r f)), Pi.smul_def]
        simp only [smul_eq_mul, integral_const_mul] }
    1 fun f ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral (L1.integrable_coeFn f).norm (ae_of_all _ fun _ ↦ norm_nonneg _))

private noncomputable def haarDualCLM (I : Set ℝ) : Lp ℝ 1 unitIntervalMeasure →L[ℝ] ℝ :=
  (volume.real I)⁻¹ • (setIntegralCLM (leftHalfSet I) - setIntegralCLM (rightHalfSet I))

private lemma haarFunc_eq_mul_measureHaarFunc {I : Set ℝ} (hI : I ∈ dyadicIntervals) :
    haarFunc I = fun t ↦ (volume.real I / 2) * measureHaarFunc unitIntervalMeasure I t := by
  ext t
  have hL : unitIntervalMeasure.real (leftHalfSet I) = volume.real I / 2 := by
    rw [unitIntervalMeasure_real_of_subset
      (subset_unitIntervalIco_of_mem_dyadicIntervals (leftHalfSet_mem_dyadicIntervals hI)),
      volume_real_leftHalfSet_of_mem_dyadicIntervals hI]
  have hR : unitIntervalMeasure.real (rightHalfSet I) = volume.real I / 2 := by
    rw [unitIntervalMeasure_real_of_subset
      (subset_unitIntervalIco_of_mem_dyadicIntervals (rightHalfSet_mem_dyadicIntervals hI)),
      volume_real_rightHalfSet_of_mem_dyadicIntervals hI]
  have hpos : volume.real I ≠ 0 := (volume_real_pos_of_mem_dyadicIntervals hI).ne'
  rw [haarFunc_apply, measureHaarFunc_apply, hL, hR]
  by_cases htL : t ∈ leftHalfSet I <;> by_cases htR : t ∈ rightHalfSet I <;>
    simp [htL, htR] <;> field_simp [hpos]

private lemma haarDualCLM_haarLp {I J : Set ℝ} (hI : I ∈ dyadicIntervals)
    (hJ : J ∈ dyadicIntervals) :
    haarDualCLM I (haarLp J) = if I = J then 1 else 0 := by
  classical
  change (volume.real I)⁻¹ *
      ((∫ t in leftHalfSet I, (haarLp J : ℝ → ℝ) t ∂unitIntervalMeasure) -
        (∫ t in rightHalfSet I, (haarLp J : ℝ → ℝ) t ∂unitIntervalMeasure)) =
      if I = J then 1 else 0
  rw [integral_congr_ae (ae_restrict_of_ae (coeFn_haarLp J)),
    integral_congr_ae (ae_restrict_of_ae (coeFn_haarLp J))]
  by_cases hIJ : I = J
  · subst hIJ; simp only [↓reduceIte]
    rw [setIntegral_congr_fun (measurableSet_leftHalfSet I)
        (fun _ ht ↦ haarFunc_of_mem_leftHalfSet ht),
      setIntegral_congr_fun (measurableSet_rightHalfSet I)
        (fun _ ht ↦ haarFunc_of_mem_rightHalfSet ht),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_neg_one,
      sub_neg_eq_add,
      unitIntervalMeasure_real_of_subset
        (subset_unitIntervalIco_of_mem_dyadicIntervals (leftHalfSet_mem_dyadicIntervals hI)),
      unitIntervalMeasure_real_of_subset
        (subset_unitIntervalIco_of_mem_dyadicIntervals (rightHalfSet_mem_dyadicIntervals hI)),
      volume_real_leftHalfSet_of_mem_dyadicIntervals hI,
      volume_real_rightHalfSet_of_mem_dyadicIntervals hI, add_halves,
      inv_mul_cancel₀ (volume_real_pos_of_mem_dyadicIntervals hI).ne']
  · simp only [hIJ, ↓reduceIte]
    have hfn : (fun t ↦ haarFunc I t * haarFunc J t) =
        (leftHalfSet I).indicator (haarFunc J) - (rightHalfSet I).indicator (haarFunc J) := by
      ext t; rw [haarFunc_apply, Pi.sub_apply]
      by_cases hL : t ∈ leftHalfSet I <;> by_cases hR : t ∈ rightHalfSet I <;> simp [hL, hR]
    have hj_int : Integrable (haarFunc J) unitIntervalMeasure :=
      (memLp_haarFunc J).integrable le_rfl
    have hint_prod : (∫ t in leftHalfSet I, haarFunc J t ∂unitIntervalMeasure) -
        (∫ t in rightHalfSet I, haarFunc J t ∂unitIntervalMeasure) =
        ∫ t, haarFunc I t * haarFunc J t ∂unitIntervalMeasure := by
      rw [hfn, Pi.sub_def,
        integral_sub (hj_int.indicator (measurableSet_leftHalfSet I))
          (hj_int.indicator (measurableSet_rightHalfSet I)),
        integral_indicator (measurableSet_leftHalfSet I),
        integral_indicator (measurableSet_rightHalfSet I)]
    rw [hint_prod, haarFunc_eq_mul_measureHaarFunc hI, haarFunc_eq_mul_measureHaarFunc hJ]
    have hmul : (fun t ↦ (volume.real I / 2 * measureHaarFunc unitIntervalMeasure I t) *
        (volume.real J / 2 * measureHaarFunc unitIntervalMeasure J t)) =
        fun t ↦ (volume.real I / 2 * (volume.real J / 2)) *
          (measureHaarFunc unitIntervalMeasure I t *
            measureHaarFunc unitIntervalMeasure J t) := by ext t; ring
    have hpos : ∀ K ∈ dyadicIntervals, 0 < unitIntervalMeasure.real K := fun K hK ↦ by
      rw [unitIntervalMeasure_real_of_subset (subset_unitIntervalIco_of_mem_dyadicIntervals hK)]
      exact volume_real_pos_of_mem_dyadicIntervals hK
    rw [hmul, integral_const_mul,
      integral_measureHaarFunc_mul_eq_zero_of_ne hpos hI hJ hIJ, mul_zero, mul_zero]

private lemma linearIndependent_of_biorthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : ℕ → V} (φ : ℕ → V →ₗ[ℝ] ℝ)
    (hbio : ∀ m r : ℕ, φ m (v r) = if r = m then 1 else 0) :
    LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s c hc m hm
  have h0 : φ m (∑ r ∈ s, c r • v r) = 0 := by rw [hc, map_zero]
  rw [map_sum] at h0; simp only [map_smul, smul_eq_mul, hbio m] at h0
  simpa [hm] using h0

/-- The closed linear span of the even-level Haar functions in $L_1([0, 1))$ is
infinite-dimensional. -/
theorem not_finiteDimensional_haarClosedSpan_evenLevelDyadicIntervals :
    ¬ FiniteDimensional ℝ (haarClosedSpan evenLevelDyadicIntervals) := by
  let Ieven : ℕ → Set ℝ := fun k ↦ dyadicAtom (2 * k) ⟨0, by positivity⟩
  have hIeven_mem : ∀ k : ℕ, Ieven k ∈ evenLevelDyadicIntervals :=
    fun k ↦ ⟨k, ⟨0, by positivity⟩, rfl⟩
  have hIeven_dyad : ∀ k : ℕ, Ieven k ∈ dyadicIntervals :=
    fun k ↦ evenLevelDyadicIntervals_subset_dyadicIntervals (hIeven_mem k)
  let v : ℕ → haarClosedSpan evenLevelDyadicIntervals :=
    fun r ↦ ⟨haarLp (Ieven r), le_haarClosedSpan _ (haarLp_mem_haarSpan (hIeven_mem r))⟩
  let φ : ℕ → haarClosedSpan evenLevelDyadicIntervals →ₗ[ℝ] ℝ :=
    fun m ↦ (haarDualCLM (Ieven m)).toLinearMap.comp
      (haarClosedSpan evenLevelDyadicIntervals).subtype
  have hbio : ∀ m r : ℕ, φ m (v r) = if r = m then 1 else 0 := fun m r ↦ by
    dsimp [φ, v]; rw [haarDualCLM_haarLp (hIeven_dyad m) (hIeven_dyad r)]
    have heq : (Ieven m = Ieven r) ↔ (r = m) :=
      ⟨fun h ↦ by have := (dyadicAtom_inj h).1; omega, fun h ↦ h ▸ rfl⟩
    simp [heq]
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite v
    (linearIndependent_of_biorthogonal φ hbio)

/-- The quotient Banach space $L_1([0, 1)) / \overline{\mathrm{span}}\{h_I : I \in
\mathrm{evenLevelDyadicIntervals}\}$ is infinite-dimensional. -/
theorem not_finiteDimensional_quotient_evenLevelDyadicIntervals :
    ¬ FiniteDimensional ℝ
      ((Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan evenLevelDyadicIntervals) := by
  let Iodd : ℕ → Set ℝ := fun m ↦ dyadicAtom (2 * m + 1) ⟨0, by positivity⟩
  have hIodd_dyad : ∀ m : ℕ, Iodd m ∈ dyadicIntervals :=
    fun m ↦ dyadicAtom_mem_dyadicIntervals (2 * m + 1) _
  have hker : ∀ m : ℕ, haarClosedSpan evenLevelDyadicIntervals ≤
      LinearMap.ker (haarDualCLM (Iodd m)).toLinearMap := fun m ↦ by
    have hspan : haarSpan evenLevelDyadicIntervals ≤
        LinearMap.ker (haarDualCLM (Iodd m)).toLinearMap := by
      rw [haarSpan_def, Submodule.span_le]
      rintro _ ⟨J, ⟨k, j, rfl⟩, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hne : Iodd m ≠ dyadicAtom (2 * k) j := fun h ↦ by
        have := (dyadicAtom_inj h).1; omega
      rw [haarDualCLM_haarLp (hIodd_dyad m) (dyadicAtom_mem_dyadicIntervals (2 * k) j)]
      simp [hne]
    have hclosed : IsClosed
        (SetLike.coe (LinearMap.ker (haarDualCLM (Iodd m)).toLinearMap)) := by
      convert (isClosed_singleton (x := (0 : ℝ))).preimage (haarDualCLM (Iodd m)).continuous
        using 1
      ext x; simp
    rw [haarClosedSpan_def]
    exact (haarSpan evenLevelDyadicIntervals).topologicalClosure_minimal hspan hclosed
  let ψ : ℕ → ((Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan evenLevelDyadicIntervals) →ₗ[ℝ] ℝ :=
    fun m ↦ (haarClosedSpan evenLevelDyadicIntervals).liftQ
      (haarDualCLM (Iodd m)).toLinearMap (hker m)
  let v : ℕ → (Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan evenLevelDyadicIntervals :=
    fun r ↦ Submodule.Quotient.mk (haarLp (Iodd r))
  have hbio : ∀ m r : ℕ, ψ m (v r) = if r = m then 1 else 0 := fun m r ↦ by
    dsimp [ψ, v]; rw [haarDualCLM_haarLp (hIodd_dyad m) (hIodd_dyad r)]
    have heq : (Iodd m = Iodd r) ↔ (r = m) :=
      ⟨fun h ↦ by have := (dyadicAtom_inj h).1; omega, fun h ↦ h ▸ rfl⟩
    simp [heq]
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite v
    (linearIndependent_of_biorthogonal ψ hbio)

/-- Non-degenerate intended-domain witness certifying that `evenLevelDyadicIntervals` is an
infinite subcollection of the dyadic intervals whose closed Haar span and quotient
$L_1([0, 1)) / Y$ are both infinite-dimensional and whose quotient $L_1([0, 1)) / Y$ has
Rademacher cotype $2$. -/
theorem evenLevel_haar_quotient_witness :
    evenLevelDyadicIntervals ⊆ dyadicIntervals ∧
      evenLevelDyadicIntervals.Infinite ∧
      ¬ FiniteDimensional ℝ (haarClosedSpan evenLevelDyadicIntervals) ∧
      ¬ FiniteDimensional ℝ
        ((Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan evenLevelDyadicIntervals) ∧
      ∃ C : ℝ≥0, TauCeti.HasCotype
        ((Lp ℝ 1 unitIntervalMeasure) ⧸ haarClosedSpan evenLevelDyadicIntervals) 2 C :=
  ⟨evenLevelDyadicIntervals_subset_dyadicIntervals,
    infinite_evenLevelDyadicIntervals,
    not_finiteDimensional_haarClosedSpan_evenLevelDyadicIntervals,
    not_finiteDimensional_quotient_evenLevelDyadicIntervals,
    haar_quotient_hasCotype_two evenLevelDyadicIntervals_subset_dyadicIntervals⟩

end Papers.arxiv_2609_31542

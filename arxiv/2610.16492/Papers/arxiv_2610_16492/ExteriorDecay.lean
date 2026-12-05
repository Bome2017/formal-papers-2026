module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jarek Liesen, Jörg Liesen,
   Petr Tichý, "On the cyclic limiting behavior of the restarted Arnoldi algorithm for real
   symmetric matrices with restart length $s=2$", arXiv:2610.16492,
   https://arxiv.org/abs/2610.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2610_16492.ActiveEigenvalues

/-!
# Nodal Polynomials and Exponential Decay of Exterior Eigenvalue Weights

Develops the opening results of Section 5 (`\label{sec:S4}`) up through the exterior weight decay
lemma (`\label{lem:exterior-decay}`) of *On the cyclic limiting behavior of the restarted Arnoldi
algorithm for real symmetric matrices with restart length $s = 2$*
(`arnoldi_s2_new.tex`):

1. **Nodal polynomial and four-factor interpolation** (`nodePoly`,
   `doubleLimitPoly_eq_nodePoly_add_C`): for a finite set $S \subset \mathbb{R}$, defines
   $\Pi_S(X) = \prod_{\mu \in S} (X - \mu)$ and proves $p_* q_* = \Pi_S + H$ whenever
   $|S| = 4$ for $S = \{\mu \in S_{\mathrm{tail}} : (p_* q_*)(\mu) = H\}$.
2. **Existence of a grade-four even cluster point**
   (`exists_grade_four_even_clusterPt_of_not_tendsto`): whenever the even-index subsequence
   $(v_{2j})$ fails to converge, finiteness of grade-$3$ even cluster points and vanishing
   two-step distance yield an even-index cluster point $v_*$ with $m(A, v_*) = 4$.
3. **Exterior weight sum and nodal inner-product bounds** (`exteriorWeightSum`,
   `krylovPolyInner_nodePoly_eq_sum_sdiff`, `abs_krylovPolyInner_nodePoly_le`,
   `abs_krylovPolyInner_nodePoly_le_const`, `krylovPolyInner_nodePoly_self_le`): defines
   $\varepsilon_k = \sum_{\mu \in S_{\mathrm{tail}} \setminus S} \langle u_\mu, v_k \rangle^2$ and
   bounds $|\langle \Pi_S, h \rangle_k|$ and $\langle \Pi_S, \Pi_S \rangle_k$ by multiples of
   $\varepsilon_k$ after active-eigenvalue stabilization.
4. **Exponential decay of exterior weights** (`exists_exteriorWeightSum_decay`): when $|S| = 4$
   and $(v_{2j})$ admits a cluster point of Krylov grade $4$, Lagrange interpolation on $S$ and
   quadratic logarithmic Taylor cancellation exclude $(p_* q_*)(\mu) = -H$ for exterior
   eigenvalues $\mu \in S_{\mathrm{tail}} \setminus S$, yielding $C > 0$ and $0 < \theta < 1$ with
   $\varepsilon_k \le C \theta^k$ eventually.

## Main declarations

- `Papers.«arxiv-2610.16492».nodePoly`, `Papers.«arxiv-2610.16492».nodePoly_def`,
  `Papers.«arxiv-2610.16492».nodePoly_monic`,
  `Papers.«arxiv-2610.16492».nodePoly_natDegree`, `Papers.«arxiv-2610.16492».nodePoly_eval`,
  `Papers.«arxiv-2610.16492».nodePoly_eval_eq_zero_of_mem`,
  `Papers.«arxiv-2610.16492».doubleLimitPoly_eq_nodePoly_add_C`.
- `Papers.«arxiv-2610.16492».exists_grade_four_even_clusterPt_of_not_tendsto`.
- `Papers.«arxiv-2610.16492».exteriorWeightSum`, `Papers.«arxiv-2610.16492».exteriorWeightSum_def`,
  `Papers.«arxiv-2610.16492».exteriorWeightSum_nonneg`,
   `Papers.«arxiv-2610.16492».exteriorWeightSum_le_one`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_nodePoly_eq_sum_sdiff`,
  `Papers.«arxiv-2610.16492».abs_krylovPolyInner_nodePoly_le`,
  `Papers.«arxiv-2610.16492».abs_krylovPolyInner_nodePoly_le_const`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_nodePoly_self_le`.
- `Papers.«arxiv-2610.16492».exists_exteriorWeightSum_decay`.

## Source correspondence

- `arnoldi_s2_new.tex`, Section `\label{sec:S4}`:
  - `\eqref{eq:four-factor}`: `nodePoly`, `nodePoly_def`, `nodePoly_monic`, `nodePoly_natDegree`,
    `nodePoly_eval`, `nodePoly_eval_eq_zero_of_mem`, `doubleLimitPoly_eq_nodePoly_add_C`.
  - Opening reduction of `\label{sec:S4}` to a limit vector of grade $4$:
    `exists_grade_four_even_clusterPt_of_not_tendsto`.
  - `\eqref{eq:exterior-decay}` and nodal polynomial inner-product bounds in `\label{sec:S4}`:
    `exteriorWeightSum`, `exteriorWeightSum_def`, `exteriorWeightSum_nonneg`,
    `exteriorWeightSum_le_one`, `krylovPolyInner_nodePoly_eq_sum_sdiff`,
    `abs_krylovPolyInner_nodePoly_le`, `abs_krylovPolyInner_nodePoly_le_const`,
    `krylovPolyInner_nodePoly_self_le`.
  - `\label{lem:exterior-decay}` (`\eqref{eq:exterior-decay}`):
    `exists_exteriorWeightSum_decay`.
-/

public section

namespace Papers.arxiv_2610_16492

open Filter Matrix Polynomial Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Nodal Polynomial and Four-Factor Interpolation Identity -/

section NodePoly

/-- The monic nodal polynomial $\Pi_S(X) = \prod_{\mu \in S} (X - \mu)$ vanishing on a finite set
of real nodes `S`. -/
noncomputable def nodePoly (S : Finset ℝ) : ℝ[X] :=
  ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)

/-- Definitional expansion of `Papers.«arxiv-2610.16492».nodePoly`. -/
theorem nodePoly_def (S : Finset ℝ) :
    nodePoly S = ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ) := by rfl

/-- `nodePoly S` is monic for every finite set `S : Finset ℝ`. -/
theorem nodePoly_monic (S : Finset ℝ) : (nodePoly S).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- The `natDegree` of `nodePoly S` equals `S.card`. -/
@[simp] theorem nodePoly_natDegree (S : Finset ℝ) : (nodePoly S).natDegree = S.card := by
  rw [nodePoly_def, Polynomial.natDegree_prod_of_monic S _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp

/-- Pointwise evaluation formula `(nodePoly S).eval x = ∏ μ ∈ S, (x - μ)`. -/
theorem nodePoly_eval (S : Finset ℝ) (x : ℝ) :
    (nodePoly S).eval x = ∏ μ ∈ S, (x - μ) := by rw [nodePoly_def, Polynomial.eval_prod]; simp

/-- `nodePoly S` vanishes at every node `μ ∈ S`. -/
@[simp] theorem nodePoly_eval_eq_zero_of_mem {S : Finset ℝ} {μ : ℝ} (hμ : μ ∈ S) :
    (nodePoly S).eval μ = 0 := by rw [nodePoly_eval]; exact Finset.prod_eq_zero hμ (sub_self μ)

private lemma monic_sub_mem_degreeLT {p q : ℝ[X]} {n : ℕ}
    (hp : p.Monic) (hp_deg : p.natDegree = n) (hq : q.Monic) (hq_deg : q.natDegree = n) :
    p - q ∈ Polynomial.degreeLT ℝ n := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : p - q = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0]
    refine Nat.cast_lt.mpr (Nat.lt_of_le_of_ne ?_ ?_)
    · refine Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_sub_le p q).trans ?_)
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hp_deg,
        Polynomial.degree_eq_natDegree hq.ne_zero, hq_deg]
      exact max_le le_rfl le_rfl
    · intro heq
      have hps : p.coeff n = 1 := by rw [← hp_deg]; exact hp.leadingCoeff
      have hqs : q.coeff n = 1 := by rw [← hq_deg]; exact hq.leadingCoeff
      have hlead := Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hps, hqs, sub_self] at hlead
      exact hlead rfl

/-- Four-factor identity `\eqref{eq:four-factor}`: if `pStar` and `qStar` are monic quadratic
polynomials and `S := limitActiveEigenvalues S_tail (pStar * qStar) H` has cardinality `4`, then
`pStar * qStar = nodePoly S + Polynomial.C H`. -/
theorem doubleLimitPoly_eq_nodePoly_add_C {S_tail : Finset ℝ} {pStar qStar : ℝ[X]} {H : ℝ}
    (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hcard : (limitActiveEigenvalues S_tail (pStar * qStar) H).card = 4) :
    pStar * qStar =
      nodePoly (limitActiveEigenvalues S_tail (pStar * qStar) H) + Polynomial.C H := by
  classical
  let S := limitActiveEigenvalues S_tail (pStar * qStar) H
  let QStar := pStar * qStar
  have hQ_monic : QStar.Monic := hpStar_monic.mul hqStar_monic
  have hQ_deg : QStar.natDegree = 4 := by
    rw [hpStar_monic.natDegree_mul' hqStar_monic.ne_zero, hpStar_deg, hqStar_deg]
  let R : ℝ[X] := QStar - Polynomial.C H
  have hC_lt : (Polynomial.C H).degree < QStar.degree := by
    rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  have hR_monic : R.Monic := (Polynomial.leadingCoeff_sub_of_degree_lt hC_lt).trans hQ_monic
  have hR_deg : R.natDegree = 4 :=
    (Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_sub_eq_left_of_degree_lt hC_lt)).trans
      hQ_deg
  let D : ℝ[X] := R - nodePoly S
  have hD_lt : D ∈ Polynomial.degreeLT ℝ 4 :=
    monic_sub_mem_degreeLT hR_monic hR_deg (nodePoly_monic S) ((nodePoly_natDegree S).trans hcard)
  have hD_zero : D = 0 := by
    by_contra hD_ne
    have hroots : S ⊆ D.roots.toFinset := fun μ hμ ↦
      Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hD_ne).mpr <| by
        simp [D, R, QStar, (mem_limitActiveEigenvalues_iff.mp hμ).2,
          nodePoly_eval_eq_zero_of_mem hμ]
    have hcard_le : 4 ≤ D.natDegree := hcard.symm.le.trans ((Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D)))
    have hdeg_lt : (D.natDegree : WithBot ℕ) < 4 :=
      (Polynomial.degree_eq_natDegree hD_ne).symm.trans_lt (Polynomial.mem_degreeLT.mp hD_lt)
    exact (Nat.cast_lt.mp hdeg_lt).not_ge hcard_le
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hD_zero)

end NodePoly

/-! ### 2. Existence of a Grade-Four Even Cluster Point -/

section GradeFourClusterPt
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If the even-index restarted Arnoldi subsequence `(v_{2j})` does not converge, then it admits
an even-index cluster point `vStar` of Krylov grade `4`. -/
theorem exists_grade_four_even_clusterPt_of_not_tendsto {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hnot : ¬ ∃ vStar : EuclideanSpace ℝ I,
      Tendsto (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) atTop (𝓝 vStar)) :
    ∃ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 4 := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨H, -, hH, -⟩ :=
    hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade
  by_contra! hno4
  have hfin : {vStar : EuclideanSpace ℝ I |
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j))}.Finite := by
    refine (finite_even_clusterPts_krylovBreakdownIdx_eq_three hA hv₀_norm hv₀_grade).subset ?_
    intro vStar hvStar
    have hv0 : MapClusterPt vStar atTop
        (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j + 0)) := hvStar
    have hspec := hAh.restartedArnoldi_clusterPt_spec (by omega) hv₀_norm hv₀_grade 0 hv0 hH
    have hge : 3 ≤ A.krylovBreakdownIdx vStar := hspec.2.1
    have hle : A.krylovBreakdownIdx vStar ≤ 4 := hspec.2.2.2.2
    have hne4 : A.krylovBreakdownIdx vStar ≠ 4 := hno4 vStar hvStar
    exact ⟨hvStar, by omega⟩
  have hmaps : ∀ᶠ j in atTop,
      A.restartedArnoldiSeq 2 v₀ (2 * j) ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 :=
    Eventually.of_forall fun j ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade (2 * j)
  have hstep : Tendsto
      (fun j : ℕ ↦ dist (A.restartedArnoldiSeq 2 v₀ (2 * (j + 1)))
        (A.restartedArnoldiSeq 2 v₀ (2 * j))) atTop (𝓝 0) :=
    ((hAh.tendsto_dist_restartedArnoldiSeq_add_two (by omega) hv₀_norm hv₀_grade).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ (by omega : N ≤ 2 * j)⟩)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [show 2 * (j + 1) = 2 * j + 2 by ring]
  obtain ⟨vStar, -, hvStar_lim⟩ :=
    Filter.exists_tendsto_atTop_of_setOf_mapClusterPt_finite
      (isCompact_sphere (0 : EuclideanSpace ℝ I) 1) hmaps hstep hfin
  exact hnot ⟨vStar, hvStar_lim⟩

end GradeFourClusterPt

/-! ### 3. Exterior Weight Sum and Nodal Polynomial Inner-Product Bounds -/

section ExteriorWeightSum
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The squared exterior spectral coordinate sum `\eqref{eq:exterior-decay}`
$\varepsilon_k = \sum_{\mu \in S_{\mathrm{tail}} \setminus S} \langle u_\mu, v_k \rangle^2$. -/
noncomputable def exteriorWeightSum (A : Matrix I I ℝ) (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (S_tail S : Finset ℝ) (k : ℕ) : ℝ :=
  ∑ μ ∈ S_tail \ S,
    ⟪(isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀ μ,
      A.restartedArnoldiSeq 2 v₀ k⟫_ℝ ^ 2

/-- Definitional expansion of `Papers.«arxiv-2610.16492».exteriorWeightSum`. -/
theorem exteriorWeightSum_def (A : Matrix I I ℝ) (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (S_tail S : Finset ℝ) (k : ℕ) :
    exteriorWeightSum A hA v₀ S_tail S k =
      ∑ μ ∈ S_tail \ S,
        ⟪(isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀ μ,
          A.restartedArnoldiSeq 2 v₀ k⟫_ℝ ^ 2 := by rfl

/-- `exteriorWeightSum` is always nonnegative. -/
theorem exteriorWeightSum_nonneg (A : Matrix I I ℝ) (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (S_tail S : Finset ℝ) (k : ℕ) :
    0 ≤ exteriorWeightSum A hA v₀ S_tail S k := by
  rw [exteriorWeightSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Once active eigenvalues stabilize at `S_tail` (`k ≥ K_stab`), `exteriorWeightSum` is at most
`1`. -/
theorem exteriorWeightSum_le_one {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    (S : Finset ℝ) {k : ℕ} (hk : K_stab ≤ k) :
    exteriorWeightSum A hA v₀ S_tail S k ≤ 1 := by
  have hsum_one := (restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade hS_tail hk).2.2.1
  rw [exteriorWeightSum_def, ← hsum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _

/-- For `k ≥ K_stab`, the Krylov polynomial inner product against `nodePoly S` restricts to the
exterior eigenvalue set `S_tail \ S`. -/
theorem krylovPolyInner_nodePoly_eq_sum_sdiff {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    (S : Finset ℝ) {k : ℕ} (hk : K_stab ≤ k) (h : ℝ[X]) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (nodePoly S) h =
      ∑ μ ∈ S_tail \ S, (nodePoly S).eval μ * h.eval μ *
        ⟪u μ, A.restartedArnoldiSeq 2 v₀ k⟫_ℝ ^ 2 := by
  dsimp only
  rw [krylovPolyInner_restartedArnoldiSeq_eq_sum hA v₀ k (hS_tail k hk).le (nodePoly S) h]
  refine (Finset.sum_subset Finset.sdiff_subset fun μ hμ hnot ↦ ?_).symm
  have hμS : μ ∈ S := by
    by_contra hnotS
    exact hnot (Finset.mem_sdiff.mpr ⟨hμ, hnotS⟩)
  simp [nodePoly_eval_eq_zero_of_mem hμS]

/-- Explicit pointwise bound on `|A.krylovPolyInner (v_k) (nodePoly S) h|` in terms of bounds on
`nodePoly S` and `h` over the exterior eigenvalue set `S_tail \ S`. -/
theorem abs_krylovPolyInner_nodePoly_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    (S : Finset ℝ) {k : ℕ} (hk : K_stab ≤ k) {h : ℝ[X]} {B M : ℝ}
    (hB : ∀ μ ∈ S_tail \ S, |(nodePoly S).eval μ| ≤ B)
    (hM : ∀ μ ∈ S_tail \ S, |h.eval μ| ≤ M) :
    |A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (nodePoly S) h| ≤
      B * M * exteriorWeightSum A hA v₀ S_tail S k := by
  let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
  let v := A.restartedArnoldiSeq 2 v₀
  rw [krylovPolyInner_nodePoly_eq_sum_sdiff hA hS_tail S hk h, exteriorWeightSum_def,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ hμ ↦ ?_)
  have hBμ : |(nodePoly S).eval μ| ≤ B := hB μ hμ
  have hMμ : |h.eval μ| ≤ M := hM μ hμ
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans hBμ
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ⟪u μ, v k⟫_ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hBμ hMμ (abs_nonneg _) hB_nn) (sq_nonneg _)

/-- Uniform constant bound on `|A.krylovPolyInner (v_k) (nodePoly S) h|` for `k ≥ K_stab` whenever
`|h.eval μ| ≤ M` on `S_tail`. -/
theorem abs_krylovPolyInner_nodePoly_le_const {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    (S : Finset ℝ) :
    ∃ C > 0, ∀ k ≥ K_stab, ∀ h : ℝ[X], ∀ M : ℝ, (∀ μ ∈ S_tail, |h.eval μ| ≤ M) →
      |A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (nodePoly S) h| ≤
        C * M * exteriorWeightSum A hA v₀ S_tail S k := by
  let C : ℝ := 1 + ∑ ν ∈ S_tail \ S, |(nodePoly S).eval ν|
  have hC_pos : 0 < C :=
    lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC_ge : ∀ μ ∈ S_tail \ S, |(nodePoly S).eval μ| ≤ C := fun μ hμ ↦ by
    have hle := Finset.single_le_sum (f := fun ν ↦ |(nodePoly S).eval ν|)
      (fun _ _ ↦ abs_nonneg _) hμ
    linarith
  refine ⟨C, hC_pos, fun k hk h M hM ↦ ?_⟩
  exact abs_krylovPolyInner_nodePoly_le hA hS_tail S hk hC_ge
    (fun μ hμ ↦ hM μ (Finset.sdiff_subset hμ))

/-- Uniform upper bound `A.krylovPolyInner (v_k) (nodePoly S) (nodePoly S) ≤ C * ε_k` for all
`k ≥ K_stab`. -/
theorem krylovPolyInner_nodePoly_self_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    (S : Finset ℝ) :
    ∃ C > 0, ∀ k ≥ K_stab,
      A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (nodePoly S) (nodePoly S) ≤
        C * exteriorWeightSum A hA v₀ S_tail S k := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_krylovPolyInner_nodePoly_le_const hA hS_tail S
  let M : ℝ := 1 + ∑ ν ∈ S_tail, |(nodePoly S).eval ν|
  have hM_pos : 0 < M :=
    lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM_ge : ∀ μ ∈ S_tail, |(nodePoly S).eval μ| ≤ M := fun μ hμ ↦ by
    have hle := Finset.single_le_sum (f := fun ν ↦ |(nodePoly S).eval ν|)
      (fun _ _ ↦ abs_nonneg _) hμ
    linarith
  refine ⟨C₀ * M, mul_pos hC₀_pos hM_pos, fun k hk ↦ ?_⟩
  exact (le_abs_self _).trans (hC₀ k hk (nodePoly S) M hM_ge)

end ExteriorWeightSum

/-! ### 4. Exponential Decay of Exterior Eigenvalue Weights -/

section ExteriorDecay
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma mem_degreeLE_three_of_monic_two {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = 2) :
    p ∈ Polynomial.degreeLE ℝ 3 := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
  norm_num

private lemma eq_of_tendsto_polyNorm3_sub_zero {f : ℕ → ℝ[X]} {g₁ g₂ : ℝ[X]}
    (hg₁ : g₁ ∈ Polynomial.degreeLE ℝ 3) (hg₂ : g₂ ∈ Polynomial.degreeLE ℝ 3)
    (h₁ : Tendsto (fun k ↦ polyNorm3 (f k - g₁)) atTop (𝓝 0))
    (h₂ : Tendsto (fun k ↦ polyNorm3 (f k - g₂)) atTop (𝓝 0)) : g₁ = g₂ := by
  have hsub_mem : g₁ - g₂ ∈ Polynomial.degreeLE ℝ 3 := Submodule.sub_mem _ hg₁ hg₂
  have hle : ∀ k, polyNorm3 (g₁ - g₂) ≤ polyNorm3 (f k - g₁) + polyNorm3 (f k - g₂) := fun k ↦ by
    rw [show g₁ - g₂ = -(f k - g₁) + (f k - g₂) by ring]
    exact (polyNorm3_add_le _ _).trans_eq (by rw [polyNorm3_neg])
  have h0 : polyNorm3 (g₁ - g₂) ≤ 0 :=
    ge_of_tendsto (by simpa using h₁.add h₂) (Eventually.of_forall hle)
  exact sub_eq_zero.mp ((polyNorm3_eq_zero_iff hsub_mem).mp
    (le_antisymm h0 (polyNorm3_nonneg _)))

private lemma doublePoly_sub_mem_degreeLE_three (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) {QStar : ℝ[X]} (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4) :
    A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar ∈
      Polynomial.degreeLE ℝ 3 := by
  refine (SetLike.ext_iff.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := 3)) _).mp ?_
  simp only [restartedArnoldiPoly_def]
  have hqk_deg : (A.arnoldiPoly 2 (A.restartedArnoldiSeq 2 v₀ (k + 1)) *
      A.arnoldiPoly 2 (A.restartedArnoldiSeq 2 v₀ k)).natDegree = 4 := by
    rw [(A.arnoldiPoly_monic 2 _).natDegree_mul' (A.arnoldiPoly_monic 2 _).ne_zero,
      A.arnoldiPoly_natDegree, A.arnoldiPoly_natDegree]
  exact monic_sub_mem_degreeLT ((A.arnoldiPoly_monic 2 _).mul (A.arnoldiPoly_monic 2 _))
    hqk_deg hQ_monic hQ_deg

private lemma abs_eval_le_polyNorm3_of_degreeLE_three {g : ℝ[X]}
    (hg : g ∈ Polynomial.degreeLE ℝ 3) (x : ℝ) :
    |g.eval x| ≤ (∑ j : Fin 4, |x| ^ (j : ℕ)) * polyNorm3 g := by
  have hg_lt : g ∈ Polynomial.degreeLT ℝ 4 :=
    (SetLike.ext_iff.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := 3)) g).mpr hg
  have heval : g.eval x = ∑ j : Fin 4, g.coeff (j : ℕ) * x ^ (j : ℕ) := by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv hg_lt]; rfl
  rw [heval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_pow, mul_comm (|x| ^ (j : ℕ))]
  exact mul_le_mul_of_nonneg_right (abs_coeff_le_polyNorm3 j.isLt) (pow_nonneg (abs_nonneg x) _)

private lemma tendsto_two_step_multiplier (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    {H_lim : ℝ} (hH_lim_pos : 0 < H_lim)
    (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {QStar : ℝ[X]} (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4)
    (hQ_lim : Tendsto (fun k ↦ polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar))
      atTop (𝓝 0))
    (z : ℝ) :
    Tendsto (fun k ↦ |(A.restartedArnoldiPoly 2 v₀ (k + 1) *
        A.restartedArnoldiPoly 2 v₀ k).eval z| /
      Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k *
        A.restartedArnoldiResidualSq 2 v₀ (k + 1)))
      atTop (𝓝 (|QStar.eval z| / H_lim)) := by
  have hnum := (tendsto_q_eval A v₀ hQ_monic hQ_deg hQ_lim z).abs
  have hden : Tendsto (fun k ↦ Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k *
      A.restartedArnoldiResidualSq 2 v₀ (k + 1))) atTop (𝓝 H_lim) := by
    have hprod := hH.mul (hH.comp (tendsto_add_atTop_nat 1))
    simpa [Real.sqrt_mul_self hH_lim_pos.le] using hprod.sqrt
  exact hnum.div hden hH_lim_pos.ne'

private lemma abs_eval_doubleLimit_le_of_mem_sdiff {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH_lim_pos : 0 < H_lim)
    (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hp3 : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hq3 : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hQ_m : (pStar * qStar).Monic) (hQ_d : (pStar * qStar).natDegree = 4)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hQ_lim : Tendsto (fun k ↦ polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - pStar * qStar))
      atTop (𝓝 0))
    {μ : ℝ} (hμ : μ ∈ S_tail \ limitActiveEigenvalues S_tail (pStar * qStar) H_lim) :
    |(pStar * qStar).eval μ| ≤ H_lim := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨hμ_tail, hμ_notS⟩ := Finset.mem_sdiff.mp hμ
  by_contra! hgt
  have hratio_gt : 1 < |(pStar * qStar).eval μ| / H_lim := (one_lt_div hH_lim_pos).mpr hgt
  have hmult := tendsto_two_step_multiplier A v₀ hH_lim_pos hH hQ_m hQ_d hQ_lim μ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmult.eventually (Ioi_mem_nhds hratio_gt))
  let K₀ : ℕ := max K_stab N₀
  let u := hAh.activeUnitEigenvector v₀
  let v := A.restartedArnoldiSeq 2 v₀
  have hν_pos : 0 < |⟪u μ, v K₀⟫_ℝ| := abs_pos.mpr
    ((restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade hS_tail
      (le_max_left K_stab N₀)).2.2.2 μ hμ_tail)
  have hgrow : ∀ n : ℕ, |⟪u μ, v K₀⟫_ℝ| ≤ |⟪u μ, v (K₀ + 2 * n)⟫_ℝ| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm_ge := (hN₀ (K₀ + 2 * n)
        ((le_max_right K_stab N₀).trans (Nat.le_add_right K₀ _))).le
      have hH_pos := fun m ↦ hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade m
      have hrec := inner_activeUnitEigenvector_restartedArnoldiSeq_add_two hA hv₀_grade
        (K₀ + 2 * n) μ
      rw [show K₀ + 2 * (n + 1) = K₀ + 2 * n + 2 by ring]
      dsimp only [u, v] at ih ⊢
      rw [hrec, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos (hH_pos _) (hH_pos _)))]
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) hm_ge)
  have hzero := tendsto_inner_activeUnitEigenvector_zero_of_notMem hA hv₀_norm hv₀_grade
    hS_tail hH hp3 hq3 hpStar hqStar hμ_notS
  dsimp only at hzero
  have hzero_abs : Tendsto (fun k : ℕ ↦ |⟪u μ, v k⟫_ℝ|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hzero.abs
  have hsub_zero : Tendsto (fun n : ℕ ↦ |⟪u μ, v (K₀ + 2 * n)⟫_ℝ|) atTop (𝓝 0) :=
    (hzero_abs.comp
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ (by omega : M ≤ K₀ + 2 * n)⟩)).congr
      fun _ ↦ rfl
  exact hν_pos.not_ge (ge_of_tendsto hsub_zero (Eventually.of_forall hgrow))

private lemma log_abs_inner_add_two_sub {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) (k : ℕ) {z : ℝ}
    (hν_ne : ⟪(isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀ z,
      A.restartedArnoldiSeq 2 v₀ k⟫_ℝ ≠ 0)
    (hq_ne : (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k).eval z ≠ 0) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    let v := A.restartedArnoldiSeq 2 v₀
    let H := A.restartedArnoldiResidualSq 2 v₀
    let q := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k
    Real.log |⟪u z, v (k + 2)⟫_ℝ| - Real.log |⟪u z, v k⟫_ℝ| =
      Real.log |q.eval z| - (Real.log (H k) + Real.log (H (k + 1))) / 2 := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hHk := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
  have hHk1 := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade (k + 1)
  have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos hHk hHk1)
  dsimp only
  rw [inner_activeUnitEigenvector_restartedArnoldiSeq_add_two hA hv₀_grade k z,
    abs_mul, abs_div, abs_of_pos hsqrt_pos,
    Real.log_mul (div_ne_zero (abs_ne_zero.mpr hq_ne) hsqrt_pos.ne') (abs_ne_zero.mpr hν_ne),
    Real.log_div (abs_ne_zero.mpr hq_ne) hsqrt_pos.ne',
    Real.log_sqrt (mul_pos hHk hHk1).le, Real.log_mul hHk.ne' hHk1.ne']
  ring

private lemma log_lyapunov_lt_add_two_eventually {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH_lim_pos : 0 < H_lim)
    (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    (hH_lt_succ : ∀ k : ℕ,
      A.restartedArnoldiResidualSq 2 v₀ k < A.restartedArnoldiResidualSq 2 v₀ (k + 1))
    (hH_lt_lim : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ k < H_lim)
    {QStar : ℝ[X]} (hQ_monic : QStar.Monic) (hQ_deg : QStar.natDegree = 4)
    {C_poly : ℝ} (hC_poly_pos : 0 < C_poly)
    (hQ_tail : ∀ k : ℕ, polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar) ≤
        C_poly * (H_lim - A.restartedArnoldiResidualSq 2 v₀ k))
    {μ : ℝ} (hμ_tail : μ ∈ S_tail) (hQ_neg : QStar.eval μ = -H_lim)
    {lam : Fin 4 → ℝ} (hlam_tail : ∀ i : Fin 4, lam i ∈ S_tail)
    (hlam_Q : ∀ i : Fin 4, QStar.eval (lam i) = H_lim)
    {β : Fin 4 → ℝ} (hβ_sum : ∑ i : Fin 4, β i = 1)
    (hβ_interp : ∀ g : ℝ[X], g ∈ Polynomial.degreeLE ℝ 3 →
      g.eval μ = ∑ i : Fin 4, g.eval (lam i) * β i) :
    let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
    let v := A.restartedArnoldiSeq 2 v₀
    let L : ℕ → ℝ := fun k ↦
      Real.log |⟪u μ, v k⟫_ℝ| + ∑ i : Fin 4, β i * Real.log |⟪u (lam i), v k⟫_ℝ|
    ∀ᶠ k in atTop, L k < L (k + 2) := by
  let u := (isHermitian_iff_isSymm.mpr hA).activeUnitEigenvector v₀
  let v := A.restartedArnoldiSeq 2 v₀
  let H := A.restartedArnoldiResidualSq 2 v₀
  let q := fun k : ℕ ↦ A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k
  let e := fun k : ℕ ↦ q k - QStar
  let h := fun k : ℕ ↦ H_lim - H k
  let L : ℕ → ℝ := fun k ↦
    Real.log |⟪u μ, v k⟫_ℝ| + ∑ i : Fin 4, β i * Real.log |⟪u (lam i), v k⟫_ℝ|
  change ∀ᶠ k in atTop, L k < L (k + 2)
  let W : ℝ → ℝ := fun z ↦ ∑ j : Fin 4, |z| ^ (j : ℕ)
  have hW_pos : ∀ z : ℝ, 0 < W z := fun z ↦ by
    dsimp only [W]; rw [Fin.sum_univ_four]; simp only [Fin.val_zero, pow_zero]; positivity
  let M : ℝ := (W μ + ∑ i : Fin 4, W (lam i)) * C_poly / H_lim
  have hM_pos : 0 < M := div_pos (mul_pos (add_pos (hW_pos μ)
    (Finset.sum_pos (fun i _ ↦ hW_pos (lam i)) Finset.univ_nonempty)) hC_poly_pos) hH_lim_pos
  let C_quad : ℝ := M ^ 2 * (1 + ∑ i : Fin 4, |β i|) + 2 / H_lim ^ 2
  have hC_quad_pos : 0 < C_quad := add_pos (mul_pos (sq_pos_of_pos hM_pos)
    (lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
    (div_pos two_pos (sq_pos_of_pos hH_lim_pos))
  let δ : ℝ := min (H_lim / 2) (min ((1 / 2) / M) ((1 / H_lim) / C_quad))
  have hδ_pos : 0 < δ := lt_min (half_pos hH_lim_pos) (lt_min (by positivity) (by positivity))
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (tendsto_const_nhds (x := H_lim)).sub hH
  filter_upwards [eventually_ge_atTop K_stab,
    hh_lim.eventually (Iio_mem_nhds hδ_pos)] with k hk hh_lt
  have hhk_pos : 0 < h k := sub_pos.mpr (hH_lt_lim k)
  have hhk1_pos : 0 < h (k + 1) := sub_pos.mpr (hH_lt_lim (k + 1))
  have hhk1_le : h (k + 1) ≤ h k := by dsimp only [h]; linarith [hH_lt_succ k]
  have hh_half : h k ≤ H_lim / 2 := (le_of_lt hh_lt).trans (min_le_left _ _)
  have hh_M : M * h k ≤ 1 / 2 := (le_div_iff₀' hM_pos).mp
    ((le_of_lt hh_lt).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_quad : C_quad * h k < 1 / H_lim := (lt_div_iff₀' hC_quad_pos).mp
    (lt_of_lt_of_le hh_lt ((min_le_right _ _).trans (min_le_right _ _)))
  have he_deg : e k ∈ Polynomial.degreeLE ℝ 3 :=
    doublePoly_sub_mem_degreeLE_three A v₀ k hQ_monic hQ_deg
  have he_bound : ∀ z : ℝ, W z ≤ W μ + ∑ i : Fin 4, W (lam i) →
      |(e k).eval z| / H_lim ≤ M * h k := fun z hz ↦ by
    have h1 := (abs_eval_le_polyNorm3_of_degreeLE_three he_deg z).trans
      (mul_le_mul_of_nonneg_left (hQ_tail k) (hW_pos z).le)
    calc
      |(e k).eval z| / H_lim ≤ W z * (C_poly * h k) / H_lim :=
        div_le_div_of_nonneg_right h1 hH_lim_pos.le
      _ ≤ (W μ + ∑ i : Fin 4, W (lam i)) * (C_poly * h k) / H_lim :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hz (mul_nonneg hC_poly_pos.le hhk_pos.le)) hH_lim_pos.le
      _ = M * h k := by dsimp only [M]; ring
  let t₀ : ℝ := -(e k).eval μ / H_lim
  let t : Fin 4 → ℝ := fun i ↦ (e k).eval (lam i) / H_lim
  have ht₀_abs : |t₀| ≤ M * h k := by
    simpa [t₀, abs_div, abs_neg, abs_of_pos hH_lim_pos] using
      he_bound μ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ (hW_pos (lam i)).le))
  have ht_abs : ∀ i, |t i| ≤ M * h k := fun i ↦ by
    simpa [t, abs_div, abs_of_pos hH_lim_pos] using he_bound (lam i)
      ((Finset.single_le_sum (fun j _ ↦ (hW_pos (lam j)).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (hW_pos μ).le))
  have ht₀_Icc : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    have := abs_le.mp (ht₀_abs.trans hh_M); exact ⟨by linarith, by linarith⟩
  have ht_Icc : ∀ i, t i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun i ↦ by
    have := abs_le.mp ((ht_abs i).trans hh_M); exact ⟨by linarith, by linarith⟩
  have hq_μ_eq : -(q k).eval μ = H_lim * (1 + t₀) := by
    have hqe : (q k).eval μ = QStar.eval μ + (e k).eval μ := by simp [e, Polynomial.eval_sub]
    rw [hqe, hQ_neg]; dsimp only [t₀]; field_simp [hH_lim_pos.ne']; ring
  have hq_μ_neg : (q k).eval μ < 0 := by
    linarith [hq_μ_eq, mul_pos hH_lim_pos (by linarith [ht₀_Icc.1] : 0 < 1 + t₀)]
  have hq_lam_eq : ∀ i, (q k).eval (lam i) = H_lim * (1 + t i) := fun i ↦ by
    have hqe : (q k).eval (lam i) = QStar.eval (lam i) + (e k).eval (lam i) := by
      simp [e, Polynomial.eval_sub]
    rw [hqe, hlam_Q i]; dsimp only [t]; field_simp [hH_lim_pos.ne']
  have hq_lam_pos : ∀ i, 0 < (q k).eval (lam i) := fun i ↦ by
    rw [hq_lam_eq i]; exact mul_pos hH_lim_pos (by linarith [(ht_Icc i).1])
  have htail_ne := (restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade hS_tail hk).2.2.2
  have hL_diff : L (k + 2) - L k =
      Real.log |(q k).eval μ| + (∑ i : Fin 4, β i * Real.log |(q k).eval (lam i)|) -
        Real.log (H k) - Real.log (H (k + 1)) := by
    have hμ_step := log_abs_inner_add_two_sub hA hv₀_grade k (htail_ne μ hμ_tail) hq_μ_neg.ne
    have hlam_step := fun i ↦ log_abs_inner_add_two_sub hA hv₀_grade k
      (htail_ne (lam i) (hlam_tail i)) (hq_lam_pos i).ne'
    have hsum_sub : (∑ i : Fin 4, β i * Real.log |⟪u (lam i), v (k + 2)⟫_ℝ|) -
        (∑ i : Fin 4, β i * Real.log |⟪u (lam i), v k⟫_ℝ|) =
        (∑ i : Fin 4, β i * Real.log |(q k).eval (lam i)|) -
          (∑ i : Fin 4, β i) * ((Real.log (H k) + Real.log (H (k + 1))) / 2) := by
      calc
        (∑ i : Fin 4, β i * Real.log |⟪u (lam i), v (k + 2)⟫_ℝ|) -
            ∑ i : Fin 4, β i * Real.log |⟪u (lam i), v k⟫_ℝ|
            = ∑ i : Fin 4, (β i * Real.log |(q k).eval (lam i)| -
                β i * ((Real.log (H k) + Real.log (H (k + 1))) / 2)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_sub, hlam_step i, mul_sub]
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_mul]
    dsimp only [L]
    have hcomb : (Real.log |⟪u μ, v (k + 2)⟫_ℝ| +
          ∑ i : Fin 4, β i * Real.log |⟪u (lam i), v (k + 2)⟫_ℝ|) -
        (Real.log |⟪u μ, v k⟫_ℝ| + ∑ i : Fin 4, β i * Real.log |⟪u (lam i), v k⟫_ℝ|) =
        (Real.log |⟪u μ, v (k + 2)⟫_ℝ| - Real.log |⟪u μ, v k⟫_ℝ|) +
          ((∑ i : Fin 4, β i * Real.log |⟪u (lam i), v (k + 2)⟫_ℝ|) -
            ∑ i : Fin 4, β i * Real.log |⟪u (lam i), v k⟫_ℝ|) := by ring
    rw [hcomb, hμ_step, hsum_sub, hβ_sum]; ring
  have hlog_μ : Real.log H_lim + t₀ - M ^ 2 * h k ^ 2 ≤ Real.log |(q k).eval μ| := by
    rw [abs_of_neg hq_μ_neg, hq_μ_eq, Real.log_mul hH_lim_pos.ne' (by linarith [ht₀_Icc.1])]
    have hrem := (abs_le.mp (abs_log_one_add_sub_le_sq ht₀_Icc)).1
    have hsq : t₀ ^ 2 ≤ (M * h k) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hM_pos.le hhk_pos.le)]; exact ht₀_abs)
    rw [mul_pow] at hsq; linarith
  have hlog_lam : (∑ i : Fin 4, β i * Real.log H_lim) + (∑ i : Fin 4, β i * t i) -
      (∑ i : Fin 4, |β i|) * (M ^ 2 * h k ^ 2) ≤
      ∑ i : Fin 4, β i * Real.log |(q k).eval (lam i)| := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_of_pos (hq_lam_pos i), hq_lam_eq i,
      Real.log_mul hH_lim_pos.ne' (by linarith [(ht_Icc i).1])]
    have hrem : -(|β i| * t i ^ 2) ≤ β i * (Real.log (1 + t i) - t i) :=
      (abs_le.mp (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le_sq (ht_Icc i)) (abs_nonneg _))).1
    have hsq : t i ^ 2 ≤ (M * h k) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hM_pos.le hhk_pos.le)]; exact ht_abs i)
    rw [mul_pow] at hsq
    linarith [mul_le_mul_of_nonneg_left hsq (abs_nonneg (β i))]
  have hlog_H_step : ∀ m : ℕ, 0 < h m → h m ≤ h k →
      -Real.log H_lim + h m / H_lim - (1 / H_lim ^ 2) * h k ^ 2 ≤ -Real.log (H m) :=
    fun m hhm_pos hhm_le ↦ by
      let s : ℝ := -(h m / H_lim)
      have hs_Icc : s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hdiv : h m / H_lim ≤ 1 / 2 :=
          (div_le_div_of_nonneg_right (hhm_le.trans hh_half) hH_lim_pos.le).trans_eq
            (by field_simp [hH_lim_pos.ne'])
        have hnn : 0 ≤ h m / H_lim := div_nonneg hhm_pos.le hH_lim_pos.le
        exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
      have hHm_eq : H m = H_lim * (1 + s) := by
        dsimp only [h, s]; field_simp [hH_lim_pos.ne']; ring
      rw [hHm_eq, Real.log_mul hH_lim_pos.ne' (by linarith [hs_Icc.1])]
      have hrem := (abs_le.mp (abs_log_one_add_sub_le_sq hs_Icc)).2
      have hsq_le : s ^ 2 ≤ (1 / H_lim ^ 2) * h k ^ 2 := by
        have h1 : h m ^ 2 ≤ h k ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hhm_pos, abs_of_pos hhk_pos]; exact hhm_le)
        calc
          s ^ 2 = (1 / H_lim ^ 2) * h m ^ 2 := by dsimp only [s]; ring
          _ ≤ (1 / H_lim ^ 2) * h k ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      dsimp only [s] at hrem; linarith
  have hlog_Hk := hlog_H_step k hhk_pos le_rfl
  have hlog_Hk1 : -Real.log H_lim - (1 / H_lim ^ 2) * h k ^ 2 ≤ -Real.log (H (k + 1)) := by
    linarith [hlog_H_step (k + 1) hhk1_pos hhk1_le, div_pos hhk1_pos hH_lim_pos]
  have hconst_cancel : Real.log H_lim + (∑ i : Fin 4, β i * Real.log H_lim) -
      Real.log H_lim - Real.log H_lim = 0 := by
    rw [← Finset.sum_mul, hβ_sum, one_mul]; ring
  have hlin_cancel : t₀ + (∑ i : Fin 4, β i * t i) = 0 := by
    dsimp only [t₀, t]
    have hsum_eq : (∑ i : Fin 4, β i * ((e k).eval (lam i) / H_lim)) =
        (∑ i : Fin 4, (e k).eval (lam i) * β i) / H_lim := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq, ← hβ_interp (e k) he_deg, neg_div]; ring
  have hrem_combine : M ^ 2 * h k ^ 2 + (∑ i : Fin 4, |β i|) * (M ^ 2 * h k ^ 2) +
      (1 / H_lim ^ 2) * h k ^ 2 + (1 / H_lim ^ 2) * h k ^ 2 = C_quad * h k ^ 2 := by
    dsimp only [C_quad]; ring
  have hlower : h k * (1 / H_lim - C_quad * h k) ≤ L (k + 2) - L k := by
    rw [show h k * (1 / H_lim - C_quad * h k) = h k / H_lim - C_quad * h k ^ 2 by ring, hL_diff]
    linarith [hlog_μ, hlog_lam, hlog_Hk, hlog_Hk1, hconst_cancel, hlin_cancel, hrem_combine]
  linarith [mul_pos hhk_pos (sub_pos.mpr hh_quad), hlower]

private lemma eval_doubleLimit_ne_neg_of_mem_sdiff {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH_lim_pos : 0 < H_lim)
    (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hp3 : pStar ∈ Polynomial.degreeLE ℝ 3)
    (hq3 : qStar ∈ Polynomial.degreeLE ℝ 3)
    (hQ_m : (pStar * qStar).Monic) (hQ_d : (pStar * qStar).natDegree = 4)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    {C_poly : ℝ} (hC_poly_pos : 0 < C_poly)
    (hQ_tail : ∀ k : ℕ, polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - pStar * qStar) ≤
        C_poly * (H_lim - A.restartedArnoldiResidualSq 2 v₀ k))
    (hS_card : (limitActiveEigenvalues S_tail (pStar * qStar) H_lim).card = 4)
    (hgrade4 : ∃ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 4)
    {μ : ℝ} (hμ : μ ∈ S_tail \ limitActiveEigenvalues S_tail (pStar * qStar) H_lim) :
    (pStar * qStar).eval μ ≠ -H_lim := by
  intro hQ_neg
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let S := limitActiveEigenvalues S_tail (pStar * qStar) H_lim
  obtain ⟨hμ_tail, hμ_notS⟩ := Finset.mem_sdiff.mp hμ
  obtain ⟨hH_lt_succ, hH_lt_lim⟩ := strict_residualSq_lt_limit hA hv₀_norm hv₀_grade hH hne
  let eFin : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS_card)).symm
  let lam : Fin 4 → ℝ := fun i ↦ (eFin i : ℝ)
  have hlam_inj : Function.Injective lam := Subtype.val_injective.comp eFin.injective
  have hlam_S : ∀ i : Fin 4, lam i ∈ S := fun i ↦ (eFin i).2
  obtain ⟨β, hβ_sum, hβ_interp⟩ := exists_lagrange_weights_four hlam_inj μ
  let u := hAh.activeUnitEigenvector v₀
  let v := A.restartedArnoldiSeq 2 v₀
  let g : EuclideanSpace ℝ I → ℝ := fun w ↦ ∑ i : Fin 4, β i * Real.log |⟪u (lam i), w⟫_ℝ|
  let L : ℕ → ℝ := fun k ↦ Real.log |⟪u μ, v k⟫_ℝ| + g (v k)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp <|
    log_lyapunov_lt_add_two_eventually hA hv₀_norm hv₀_grade hS_tail hH_lim_pos hH
      hH_lt_succ hH_lt_lim hQ_m hQ_d hC_poly_pos hQ_tail hμ_tail hQ_neg
      (fun i ↦ (mem_limitActiveEigenvalues_iff.mp (hlam_S i)).1)
      (fun i ↦ (mem_limitActiveEigenvalues_iff.mp (hlam_S i)).2) hβ_sum hβ_interp
  let J₀ : ℕ := max K_stab K₁
  have hL_even_mono : ∀ n : ℕ, L (2 * J₀) ≤ L (2 * (J₀ + n)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (J₀ + (n + 1)) = 2 * (J₀ + n) + 2 by ring]
      exact ih.trans (hK₁ (2 * (J₀ + n)) (by have := le_max_right K_stab K₁; omega)).le
  obtain ⟨vStar, hvStar, hvStar_grade⟩ := hgrade4
  have hv0 : MapClusterPt vStar atTop (fun j : ℕ ↦ v (2 * j + 0)) := hvStar
  have hact_sub : hAh.activeEigenvalues vStar ⊆ S :=
    (activeEigenvalues_clusterPt_subset_limitActive hA hv₀_norm hv₀_grade hS_tail hH
      hp3 hq3 hpStar hqStar).1 0 vStar hv0
  have hact_eq : hAh.activeEigenvalues vStar = S := Finset.eq_of_subset_of_card_le hact_sub
    ((hAh.krylovBreakdownIdx_eq_card_activeEigenvalues vStar).symm.trans
      (hvStar_grade.trans hS_card.symm)).ge
  have hvStar_ne_iff :=
    (clusterPt_restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade hS_tail 0 hv0).2.2.2
  have hg_cont : ContinuousAt g vStar :=
    tendsto_finsetSum _ fun i _ ↦ continuousAt_const.mul <|
      (((innerSL ℝ (u (lam i))).continuous.abs).continuousAt).log <|
        abs_ne_zero.mpr ((hvStar_ne_iff (lam i)).mpr (hact_eq.symm ▸ hlam_S i))
  have hg_clust : MapClusterPt (g vStar) atTop (fun j : ℕ ↦ g (v (2 * j))) :=
    Filter.mapClusterPt_comp_of_continuousAt hvStar hg_cont
  have hfreq_g : ∃ᶠ j in atTop, g (v (2 * j)) < g vStar + 1 :=
    mapClusterPt_iff_frequently.mp hg_clust (Set.Iio (g vStar + 1)) (Iio_mem_nhds (by linarith))
  have hμ_zero := tendsto_inner_activeUnitEigenvector_zero_of_notMem hA hv₀_norm hv₀_grade
    hS_tail hH hp3 hq3 hpStar hqStar hμ_notS
  dsimp only at hμ_zero
  have hμ_abs : Tendsto (fun k : ℕ ↦ |⟪u μ, v k⟫_ℝ|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hμ_zero.abs
  have hμ_even_zero : Tendsto (fun j : ℕ ↦ |⟪u μ, v (2 * j)⟫_ℝ|) atTop (𝓝 0) :=
    (hμ_abs.comp
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun j hj ↦ (by omega : M ≤ 2 * j)⟩)).congr
      fun _ ↦ rfl
  let B : ℝ := L (2 * J₀) - g vStar - 2
  have hev_μ : ∀ᶠ j in atTop, J₀ ≤ j ∧ |⟪u μ, v (2 * j)⟫_ℝ| < Real.exp B :=
    (eventually_ge_atTop J₀).and (hμ_even_zero.eventually (Iio_mem_nhds (Real.exp_pos B)))
  obtain ⟨j, hj_g, hj_ge, hj_μ⟩ := (hfreq_g.and_eventually hev_μ).exists
  have h2j_stab : K_stab ≤ 2 * j := by have := le_max_left K_stab K₁; omega
  have hμ_pos : 0 < |⟪u μ, v (2 * j)⟫_ℝ| := abs_pos.mpr
    ((restartedArnoldiSeq_tail_expansion hA hv₀_norm hv₀_grade hS_tail h2j_stab).2.2.2 μ hμ_tail)
  have hlog_lt : Real.log |⟪u μ, v (2 * j)⟫_ℝ| < B := by
    simpa [Real.log_exp] using Real.log_lt_log hμ_pos hj_μ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj_ge
  have hL_ge : L (2 * J₀) ≤ L (2 * (J₀ + n)) := hL_even_mono n
  dsimp only [L, B] at hlog_lt hj_g hL_ge
  linarith

/-- Exponential decay of exterior eigenvalue weights (`\label{lem:exterior-decay}`,
`\eqref{eq:exterior-decay}`): when `H (k + 1) ≠ H k` for all `k`, active eigenvalues stabilize at
`S_tail`, `S := limitActiveEigenvalues S_tail (pStar * qStar) H_lim` has cardinality `4`, and the
even-index subsequence admits a cluster point of Krylov grade `4`, there exist constants `C > 0`
and `0 < θ < 1` such that `exteriorWeightSum A hA v₀ S_tail S k ≤ C * θ ^ k` eventually. -/
theorem exists_exteriorWeightSum_decay {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hS_card : (limitActiveEigenvalues S_tail (pStar * qStar) H_lim).card = 4)
    (hgrade4 : ∃ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 4) :
    ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ᶠ k in atTop,
        exteriorWeightSum A hA v₀ S_tail
          (limitActiveEigenvalues S_tail (pStar * qStar) H_lim) k ≤ C * θ ^ k := by
  let S := limitActiveEigenvalues S_tail (pStar * qStar) H_lim
  by_cases hExt : (S_tail \ S).Nonempty
  · have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
    obtain ⟨-, hH_lt_lim⟩ := strict_residualSq_lt_limit hA hv₀_norm hv₀_grade hH hne
    have hH_lim_pos : 0 < H_lim :=
      (hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade 0).trans (hH_lt_lim 0)
    have hp3 := mem_degreeLE_three_of_monic_two hpStar_monic hpStar_deg
    have hq3 := mem_degreeLE_three_of_monic_two hqStar_monic hqStar_deg
    have hQ_m : (pStar * qStar).Monic := hpStar_monic.mul hqStar_monic
    have hQ_d : (pStar * qStar).natDegree = 4 := by
      rw [hpStar_monic.natDegree_mul' hqStar_monic.ne_zero, hpStar_deg, hqStar_deg]
    obtain ⟨C_poly, hC_poly_pos, pStar', qStar', -, -, hp'_m, hp'_d, hq'_m, hq'_d,
      hp'_lim, hq'_lim, hQ'_lim, hQ'_tail⟩ :=
        restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade hH
    have hp_eq := eq_of_tendsto_polyNorm3_sub_zero
      (mem_degreeLE_three_of_monic_two hp'_m hp'_d) hp3 hp'_lim hpStar
    have hq_eq := eq_of_tendsto_polyNorm3_sub_zero
      (mem_degreeLE_three_of_monic_two hq'_m hq'_d) hq3 hq'_lim hqStar
    rw [hp_eq, hq_eq] at hQ'_lim hQ'_tail
    have habs_lt : ∀ μ ∈ S_tail \ S, |(pStar * qStar).eval μ| < H_lim := fun μ hμ ↦ by
      have hle := abs_eval_doubleLimit_le_of_mem_sdiff hA hv₀_norm hv₀_grade hS_tail
        hH_lim_pos hH hp3 hq3 hQ_m hQ_d hpStar hqStar hQ'_lim hμ
      obtain ⟨hμ_tail, hμ_notS⟩ := Finset.mem_sdiff.mp hμ
      have hne_pos : (pStar * qStar).eval μ ≠ H_lim := fun heq ↦
        hμ_notS (mem_limitActiveEigenvalues_iff.mpr ⟨hμ_tail, heq⟩)
      have hne_neg := eval_doubleLimit_ne_neg_of_mem_sdiff hA hv₀_norm hv₀_grade hne hS_tail
        hH_lim_pos hH hp3 hq3 hQ_m hQ_d hpStar hqStar hC_poly_pos hQ'_tail hS_card hgrade4 hμ
      refine lt_of_le_of_ne hle fun habs_eq ↦ ?_
      rcases abs_cases ((pStar * qStar).eval μ) with ⟨hval, _⟩ | ⟨hval, _⟩
      · exact hne_pos (hval.symm.trans habs_eq)
      · exact hne_neg (by linarith)
    let ρ_max : ℝ := (S_tail \ S).sup' hExt (fun μ ↦ |(pStar * qStar).eval μ| / H_lim)
    have hρ_nonneg : 0 ≤ ρ_max :=
      let ⟨μ₀, hμ₀⟩ := hExt
      (div_nonneg (abs_nonneg _) hH_lim_pos.le).trans
        (Finset.le_sup' (fun μ ↦ |(pStar * qStar).eval μ| / H_lim) hμ₀)
    have hρ_lt_one : ρ_max < 1 :=
      (Finset.sup'_lt_iff hExt).mpr fun μ hμ ↦ (div_lt_one hH_lim_pos).mpr (habs_lt μ hμ)
    let θ : ℝ := (1 + ρ_max) / 2
    have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
    have hθ_lt_one : θ < 1 := by dsimp only [θ]; linarith
    have hev_mult : ∀ᶠ k in atTop, ∀ μ ∈ S_tail \ S,
        |(A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k).eval μ| /
          Real.sqrt (A.restartedArnoldiResidualSq 2 v₀ k *
            A.restartedArnoldiResidualSq 2 v₀ (k + 1)) ≤ θ := by
      rw [Finset.eventually_all]
      intro μ hμ
      have hle_sup := Finset.le_sup' (fun ν ↦ |(pStar * qStar).eval ν| / H_lim) hμ
      exact (tendsto_two_step_multiplier A v₀ hH_lim_pos hH hQ_m hQ_d hQ'_lim μ).eventually
        (Iic_mem_nhds (by dsimp only [θ, ρ_max] at hle_sup ⊢; linarith))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_mult
    have hstep_eps : ∀ k ≥ K,
        exteriorWeightSum A hA v₀ S_tail S (k + 2) ≤
          θ ^ 2 * exteriorWeightSum A hA v₀ S_tail S k := fun k hk ↦ by
      rw [exteriorWeightSum_def, exteriorWeightSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun μ hμ ↦ ?_
      have hrec := inner_activeUnitEigenvector_restartedArnoldiSeq_add_two hA hv₀_grade k μ
      dsimp only at hrec; rw [hrec, mul_pow]
      have hH_pos := fun m ↦ hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade m
      have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos (hH_pos k) (hH_pos (k + 1)))
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr
        (by rw [abs_div, abs_of_pos hsqrt_pos, abs_of_pos hθ_pos]; exact hK k hk μ hμ))
        (sq_nonneg _)
    let C : ℝ := 1 + exteriorWeightSum A hA v₀ S_tail S K / θ ^ K +
      exteriorWeightSum A hA v₀ S_tail S (K + 1) / θ ^ (K + 1)
    have hiter_bound : ∀ m ≥ K, exteriorWeightSum A hA v₀ S_tail S m / θ ^ m ≤ C → ∀ n : ℕ,
        exteriorWeightSum A hA v₀ S_tail S (m + 2 * n) ≤ C * θ ^ (m + 2 * n) :=
      fun m hm hCm n ↦ by
        have hiter : exteriorWeightSum A hA v₀ S_tail S (m + 2 * n) ≤
            θ ^ (2 * n) * exteriorWeightSum A hA v₀ S_tail S m := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [show m + 2 * (n + 1) = (m + 2 * n) + 2 by ring,
              show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, mul_assoc]
            exact (hstep_eps (m + 2 * n) (by omega)).trans
              (mul_le_mul_of_nonneg_left ih (sq_nonneg θ))
        have hpow_ne : θ ^ m ≠ 0 := (pow_pos hθ_pos m).ne'
        calc
          exteriorWeightSum A hA v₀ S_tail S (m + 2 * n)
              ≤ θ ^ (2 * n) * exteriorWeightSum A hA v₀ S_tail S m := hiter
          _ = (exteriorWeightSum A hA v₀ S_tail S m / θ ^ m) * θ ^ (m + 2 * n) := by
            rw [pow_add]; field_simp [hpow_ne]
          _ ≤ C * θ ^ (m + 2 * n) :=
            mul_le_mul_of_nonneg_right hCm (pow_pos hθ_pos _).le
    have h0 : 0 ≤ exteriorWeightSum A hA v₀ S_tail S K / θ ^ K :=
      div_nonneg (exteriorWeightSum_nonneg A hA v₀ S_tail S K) (pow_pos hθ_pos K).le
    have h1 : 0 ≤ exteriorWeightSum A hA v₀ S_tail S (K + 1) / θ ^ (K + 1) :=
      div_nonneg (exteriorWeightSum_nonneg A hA v₀ S_tail S (K + 1)) (pow_pos hθ_pos (K + 1)).le
    refine ⟨C, by linarith, θ, hθ_pos, hθ_lt_one, eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rcases Nat.even_or_odd d with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [← two_mul]; exact hiter_bound K le_rfl (by linarith) n
    · rw [show K + (2 * n + 1) = (K + 1) + 2 * n by ring]
      exact hiter_bound (K + 1) (Nat.le_succ K) (by linarith) n
  · rw [Finset.not_nonempty_iff_eq_empty] at hExt
    refine ⟨1, zero_lt_one, 1 / 2, by norm_num, by norm_num, Eventually.of_forall fun k ↦ ?_⟩
    change exteriorWeightSum A hA v₀ S_tail S k ≤ 1 * (1 / 2 : ℝ) ^ k
    rw [exteriorWeightSum_def, hExt, Finset.sum_empty]
    positivity

end ExteriorDecay

end Papers.arxiv_2610_16492

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Stan van Hoesel, Valentin
   Michaux, "Optimization and complexity of inertia-type bounds on the independence and
   chromatic numbers of graph powers", arXiv:2605.00524, https://arxiv.org/abs/2605.00524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.PowerInertia
public import PaperLib.Combinatorics.SpectralGraph.HermitianPinching
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# Preliminaries, Spectral Inertia Bounds, and MILP Formulations (`arXiv:2605.00524v3`)

This module formalizes Sections 1 and 2, together with the optimization problem formulations
$\mu_k(G)$ and $\nu_k(G)$ from Section 4.1, of Aida Abiad, Stan van Hoesel, and Valentin Michaux,
*Optimization and complexity of inertia-type bounds on the independence and chromatic numbers of
graph powers* (`arXiv:2605.00524v3`).

1. **Distinct eigenvalues and multiplicities**: `distinctEigenvaluesList`,
   `numDistinctEigenvalues`, `distinctEig`, and
   `distinctEigMult` represent $\mathrm{sp}\,G = \{\theta_0^{[m_0]}, \dots,
   \theta_d^{[m_d]}\}$ with $\theta_0 > \theta_1 > \dots > \theta_d$ and $\sum_j m_j = |V|$,
   together with exact cardinality and polynomial-sum equivalence lemmas bridging
   `SimpleGraph.adjEigenvalues` and `distinctEig`.
2. **Coefficient polynomials $\mathbb{R}_k[x]$**: `coeffPoly` maps coefficient vectors
   $a : \mathrm{Fin}\,(k + 1) \to \mathbb{R}$ to polynomials of degree at most $k$, with evaluation,
   matrix-diagonal, and surjectivity characterizations.
3. **Section 1 & 2 spectral theorems**: `alpha_chi_relation`,
    `inertia_bound_alpha`, `inertia_bound_alpha_of_isPartiallyWalkRegular`,
    `first_inertia_bound_chi`, and `second_inertia_bound_chi`.
4. **Original MILP formulations**: `IsFeasibleMilp1`, `milp1Obj`,
   `milp1Opt`, `IsFeasibleMilpChi1`, `milpChi1Obj`, and
   `milpChi1Opt`, along with validity bounds proving every feasible solution bounds
   $\alpha_k(G)$ above or $\chi_k(G)$ below.
5. **Optimization problems $\mu_k(G)$ and $\nu_k(G)$**: `alphaInertiaPolyOpt` and
   `chiInertiaPolyOpt`, attainment by optimal polynomials, equivalence between the
   vertex-dependent MILP family and $\mu_k(G)$ for sufficiently small $\varepsilon > 0$,
   non-emptiness for graphs with at least one edge when $k \ge 1$, and the lower bound
   $\nu_k(G) \le \chi_k(G)$ for $k$-partially walk-regular graphs.
6. **Concrete `[Nontrivial]` witnesses**: exact evaluations of `distinctEigenvaluesList`,
   `distinctEig`, `distinctEigMult`, `alphaInertiaPolyOpt`, and `chiInertiaPolyOpt` on $K_3$
   ($k = 1$) and $C_4$ ($k = 2$).

## Main declarations

* **Distinct spectrum**: `distinctEigenvaluesList`,
  `distinctEigenvaluesList_def`, `mem_distinctEigenvaluesList_iff`,
  `distinctEigenvaluesList_nodup`, `distinctEigenvaluesList_pairwise_gt`,
  `distinctEigenvaluesList_toFinset`, `numDistinctEigenvalues`,
  `numDistinctEigenvalues_def`, `numDistinctEigenvalues_pos`,
  `numDistinctEigenvalues_le_card`, `distinctEig`,
  `distinctEig_def`, `distinctEig_strictAnti`,
  `distinctEigMult`, `distinctEigMult_def`,
  `distinctEigMult_pos`, `sum_distinctEigMult`,
  `card_adjEigenvalues_filter_eq_sum_distinctEig`,
  `card_adjEigenvalues_eval_filter_eq_sum_distinctEig`,
  `sum_eval_adjEigenvalues_eq_sum_distinctEig`.
* **Coefficient polynomials**: `coeffPoly`, `coeffPoly_def`,
  `coeff_coeffPoly`, `coeffPoly_natDegree_le`,
  `eval_coeffPoly`, `aeval_adjMatrix_coeffPoly_diag`,
  `exists_coeffPoly_eq_of_natDegree_le`.
* **Spectral theorems**: `alpha_chi_relation`, `inertia_bound_alpha`,
  `inertia_bound_alpha_of_isPartiallyWalkRegular`, `first_inertia_bound_chi`,
  `second_inertia_bound_chi`.
* **MILPs**: `IsFeasibleMilp1`, `isFeasibleMilp1_def`,
  `milp1Obj`, `milp1Obj_def`, `milp1Obj_coe_eq`,
  `milp1Opt`, `milp1Opt_def`,
  `exists_isFeasibleMilp1_eq_milp1Opt`,
  `distIndepNum_le_milp1Obj_of_isFeasible`, `distIndepNum_le_milp1Opt`,
  `IsFeasibleMilpChi1`, `isFeasibleMilpChi1_def`,
  `milpChi1Obj`, `milpChi1Obj_def`, `milpChi1Opt`,
  `milpChi1Opt_def`, `exists_isFeasibleMilpChi1_eq_milpChi1Opt`,
  `milpChi1Obj_le_distChromaticNum_of_isFeasible`,
  `milpChi1Opt_le_distChromaticNum`.
* **Optimization problems**: `alphaInertiaPolyOpt`,
  `alphaInertiaPolyOpt_def`, `alphaInertiaPolyOpt_le`,
  `alphaInertiaPolyOpt_le_card`, `exists_poly_eq_alphaInertiaPolyOpt`,
  `distIndepNum_le_alphaInertiaPolyOpt`,
  `exists_eps_milp1Opt_eq_alphaInertiaPolyOpt`, `chiInertiaPolyOpt`,
  `chiInertiaPolyOpt_def`, `le_chiInertiaPolyOpt`,
  `exists_poly_eq_chiInertiaPolyOpt`,
  `chiInertiaPolyOpt_ne_bot_of_exists_adj`,
  `chiInertiaPolyOpt_le_distChromaticNum_of_isPartiallyWalkRegular`.
* **Witnesses**: `distinctEigenvaluesList_completeGraph_fin_three`,
  `distinctEig_completeGraph_fin_three`,
  `distinctEigMult_completeGraph_fin_three`,
  `alphaInertiaPolyOpt_completeGraph_fin_three_one`,
  `chiInertiaPolyOpt_completeGraph_fin_three_one`,
  `distinctEigenvaluesList_cycleGraph_four`, `distinctEig_cycleGraph_four`,
  `distinctEigMult_cycleGraph_four`,
  `alphaInertiaPolyOpt_cycleGraph_four_two`,
  `chiInertiaPolyOpt_cycleGraph_four_two`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`):
  - Section 1, Equation (1) ($\chi_k(G) \ge |V|/\alpha_k(G)$): `alpha_chi_relation`.
  - Section 2.1 (Spectrum, multiplicities, and $\mathbb{R}_k[x]$): `distinctEigenvaluesList`,
    `numDistinctEigenvalues`, `distinctEig`, `distinctEigMult`,
    `card_adjEigenvalues_filter_eq_sum_distinctEig`,
    `sum_eval_adjEigenvalues_eq_sum_distinctEig`, `coeffPoly`.
  - Section 2.2, Theorem 2.1 (Inertia-type bound on $\alpha_k(G)$): `inertia_bound_alpha`,
    `inertia_bound_alpha_of_isPartiallyWalkRegular`.
  - Section 2.2, MILP formulation for $\alpha_k(G)$: `IsFeasibleMilp1`, `milp1Obj`, `milp1Opt`,
    `distIndepNum_le_milp1Obj_of_isFeasible`, `distIndepNum_le_milp1Opt`.
  - Section 2.3, First inertia-type lower bound on $\chi_k(G)$: `first_inertia_bound_chi`.
  - Section 2.3, Theorem 2.2 (Second inertia-type bound on $\chi_k(G)$):
    `second_inertia_bound_chi`.
  - Section 2.3, Fixed-$\ell$ MILP formulation for $\chi_k(G)$: `IsFeasibleMilpChi1`,
    `milpChi1Obj`, `milpChi1Opt`, `milpChi1Obj_le_distChromaticNum_of_isFeasible`,
    `milpChi1Opt_le_distChromaticNum`.
  - Section 4.1.1, Problem $\textsc{Poly-Inertia}_\alpha(G, k)$: `alphaInertiaPolyOpt`,
    `exists_poly_eq_alphaInertiaPolyOpt`, `distIndepNum_le_alphaInertiaPolyOpt`,
    `exists_eps_milp1Opt_eq_alphaInertiaPolyOpt`.
  - Section 4.1.2, Problem $\textsc{Poly-Inertia}_\chi(G, k)$: `chiInertiaPolyOpt`,
    `exists_poly_eq_chiInertiaPolyOpt`, `chiInertiaPolyOpt_ne_bot_of_exists_adj`,
    `chiInertiaPolyOpt_le_distChromaticNum_of_isPartiallyWalkRegular`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. Distinct Eigenvalues and Multiplicities (Section 2.1) -/

section DistinctSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The strictly decreasing list of distinct real adjacency eigenvalues of a finite simple graph
$G$, obtained by sorting `G.spectrumMultiset.toFinset` under `· ≥ ·`. -/
noncomputable def distinctEigenvaluesList (G : SimpleGraph V) [DecidableRel G.Adj] : List ℝ :=
  G.spectrumMultiset.toFinset.sort (· ≥ ·)

/-- Definitional unfolding of `distinctEigenvaluesList`. -/
theorem distinctEigenvaluesList_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    distinctEigenvaluesList G = G.spectrumMultiset.toFinset.sort (· ≥ ·) := rfl

/-- Membership in `G.distinctEigenvaluesList` coincides with membership in `G.spectrumMultiset`. -/
@[simp, grind =]
theorem mem_distinctEigenvaluesList_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    θ ∈ distinctEigenvaluesList G ↔ θ ∈ G.spectrumMultiset := by
  rw [distinctEigenvaluesList_def, Finset.mem_sort, Multiset.mem_toFinset]

/-- `G.distinctEigenvaluesList` has no duplicate entries. -/
theorem distinctEigenvaluesList_nodup (G : SimpleGraph V) [DecidableRel G.Adj] :
    (distinctEigenvaluesList G).Nodup := by
  rw [distinctEigenvaluesList_def]
  exact G.spectrumMultiset.toFinset.sort_nodup (· ≥ ·)

/-- `G.distinctEigenvaluesList` is strictly decreasing (`List.Pairwise (· > ·)`). -/
theorem distinctEigenvaluesList_pairwise_gt (G : SimpleGraph V) [DecidableRel G.Adj] :
    (distinctEigenvaluesList G).Pairwise (· > ·) := by
  rw [distinctEigenvaluesList_def]
  exact (G.spectrumMultiset.toFinset.pairwise_sort (· ≥ ·)).imp₂
    (fun _ _ hxy hne ↦ lt_of_le_of_ne hxy hne.symm) (G.spectrumMultiset.toFinset.sort_nodup (· ≥ ·))

/-- Converting `G.distinctEigenvaluesList` back to a `Finset` recovers
`G.spectrumMultiset.toFinset`. -/
@[simp]
theorem distinctEigenvaluesList_toFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (distinctEigenvaluesList G).toFinset = G.spectrumMultiset.toFinset := by
  rw [distinctEigenvaluesList_def, Finset.sort_toFinset]

/-- The number of distinct real adjacency eigenvalues of a finite simple graph $G$. -/
noncomputable def numDistinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (distinctEigenvaluesList G).length

/-- Definitional unfolding of `numDistinctEigenvalues`. -/
theorem numDistinctEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    numDistinctEigenvalues G = (distinctEigenvaluesList G).length := rfl

/-- `G.numDistinctEigenvalues` equals `G.spectrumMultiset.toFinset.card`. -/
theorem numDistinctEigenvalues_eq_card_toFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    numDistinctEigenvalues G = G.spectrumMultiset.toFinset.card := by
  rw [numDistinctEigenvalues_def, distinctEigenvaluesList_def, Finset.length_sort]

/-- Every nonempty finite simple graph has at least one distinct adjacency eigenvalue. -/
theorem numDistinctEigenvalues_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < numDistinctEigenvalues G := by
  rw [numDistinctEigenvalues_eq_card_toFinset, Finset.card_pos]
  obtain ⟨θ, hθ⟩ := Multiset.card_pos_iff_exists_mem.mp (G.card_spectrumMultiset ▸ Fintype.card_pos)
  exact ⟨θ, Multiset.mem_toFinset.mpr hθ⟩

/-- The number of distinct eigenvalues never exceeds $|V|$. -/
theorem numDistinctEigenvalues_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    numDistinctEigenvalues G ≤ Fintype.card V := by
  rw [numDistinctEigenvalues_eq_card_toFinset, ← G.card_spectrumMultiset]
  exact Multiset.toFinset_card_le G.spectrumMultiset

/-- The $j$-th distinct real adjacency eigenvalue $\theta_j$ of $G$, ordered strictly decreasingly
for $j : \mathrm{Fin}\,(G.\mathrm{numDistinctEigenvalues})$. -/
noncomputable def distinctEig (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) : ℝ :=
  (distinctEigenvaluesList G)[j.1]

/-- Definitional unfolding of `distinctEig`. -/
theorem distinctEig_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) :
    distinctEig G j = (distinctEigenvaluesList G)[j.1] := rfl

/-- The distinct eigenvalues `G.distinctEig` are strictly decreasing
($\theta_0 > \theta_1 > \dots$). -/
theorem distinctEig_strictAnti (G : SimpleGraph V) [DecidableRel G.Adj] :
    StrictAnti (distinctEig G) := fun j₁ j₂ hj ↦
  (List.pairwise_iff_getElem.mp (distinctEigenvaluesList_pairwise_gt G)) j₁.1 j₂.1 j₁.2 j₂.2 hj

/-- Distinct eigenvalue indices correspond to distinct eigenvalues. -/
theorem distinctEig_injective (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (distinctEig G) :=
  (distinctEig_strictAnti G).injective

/-- Every `G.distinctEig j` belongs to `G.spectrumMultiset`. -/
theorem distinctEig_mem_spectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) :
    distinctEig G j ∈ G.spectrumMultiset := by
  rw [← mem_distinctEigenvaluesList_iff G, distinctEig_def]
  exact List.getElem_mem j.2

/-- Every element of `G.spectrumMultiset` appears as `G.distinctEig j` for some index $j$. -/
theorem exists_distinctEig_eq_of_mem_spectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj]
    {θ : ℝ} (hθ : θ ∈ G.spectrumMultiset) :
    ∃ j : Fin (numDistinctEigenvalues G), distinctEig G j = θ := by
  rw [← mem_distinctEigenvaluesList_iff G] at hθ
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hθ
  exact ⟨⟨k, hk⟩, hget⟩

/-- Every eigenvalue `G.adjEigenvalues i` equals `G.distinctEig j` for a unique index $j$. -/
theorem exists_distinctEig_eq_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    ∃ j : Fin (numDistinctEigenvalues G), distinctEig G j = G.adjEigenvalues i := by
  refine exists_distinctEig_eq_of_mem_spectrumMultiset G ?_
  rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

/-- The multiplicity $m_j$ of the $j$-th distinct adjacency eigenvalue `G.distinctEig j`. -/
noncomputable def distinctEigMult (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) : ℕ :=
  G.eigenvalueMultiplicity (distinctEig G j)

/-- Definitional unfolding of `distinctEigMult`. -/
theorem distinctEigMult_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) :
    distinctEigMult G j = G.eigenvalueMultiplicity (distinctEig G j) := rfl

/-- Every distinct eigenvalue multiplicity `G.distinctEigMult j` is strictly positive. -/
theorem distinctEigMult_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) :
    0 < distinctEigMult G j := by
  rw [distinctEigMult_def, ← G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity]
  exact distinctEig_mem_spectrumMultiset G j

/-- `G.distinctEigMult j` counts the indices $i$ whose eigenvalue `G.adjEigenvalues i` equals
`G.distinctEig j`. -/
theorem distinctEigMult_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (numDistinctEigenvalues G)) :
    distinctEigMult G j =
      #{i : Fin (Fintype.card V) | G.adjEigenvalues i = distinctEig G j} := by
  rw [distinctEigMult_def, G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues]

private lemma sum_adjEigenvalues_fun_eq_sum_distinctEig {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → M) :
    ∑ i : Fin (Fintype.card V), f (G.adjEigenvalues i) =
      ∑ j : Fin (numDistinctEigenvalues G), distinctEigMult G j • f (distinctEig G j) := by
  let idx : Fin (Fintype.card V) → Fin (numDistinctEigenvalues G) :=
    fun i ↦ (exists_distinctEig_eq_adjEigenvalues G i).choose
  have hidx_eq : ∀ i, distinctEig G (idx i) = G.adjEigenvalues i :=
    fun i ↦ (exists_distinctEig_eq_adjEigenvalues G i).choose_spec
  have hrew : ∑ i : Fin (Fintype.card V), f (G.adjEigenvalues i) =
      ∑ i : Fin (Fintype.card V), f (distinctEig G (idx i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hidx_eq i]
  rw [hrew, ← Finset.sum_fiberwise Finset.univ idx (fun i ↦ f (distinctEig G (idx i)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), f (distinctEig G (idx i)) =
      ∑ _i ∈ Finset.univ.filter (fun i ↦ idx i = j), f (distinctEig G j) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have hfilt : (Finset.univ.filter fun i ↦ idx i = j) =
      (Finset.univ.filter fun i ↦ G.adjEigenvalues i = distinctEig G j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h ▸ (hidx_eq i).symm, fun h ↦ distinctEig_injective G ((hidx_eq i).trans h)⟩
  rw [hconst, Finset.sum_const, hfilt, ← distinctEigMult_eq_card_filter G j]

/-- The multiplicities of all distinct eigenvalues sum to $|V|$. -/
@[simp, grind =]
theorem sum_distinctEigMult (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ j : Fin (numDistinctEigenvalues G), distinctEigMult G j = Fintype.card V := by
  simpa [smul_eq_mul] using (sum_adjEigenvalues_fun_eq_sum_distinctEig G (fun _ ↦ (1 : ℕ))).symm

/-- Counting adjacency eigenvalues satisfying a predicate $P$ equals summing the multiplicities
`G.distinctEigMult j` over distinct eigenvalues satisfying $P$. -/
theorem card_adjEigenvalues_filter_eq_sum_distinctEig (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card V) | P (G.adjEigenvalues i)} =
      ∑ j with P (distinctEig G j), distinctEigMult G j := by
  have h := sum_adjEigenvalues_fun_eq_sum_distinctEig G (fun x : ℝ ↦ if P x then (1 : ℕ) else 0)
  rw [Finset.card_filter]
  refine h.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [smul_eq_mul]

/-- Specialization of `card_adjEigenvalues_filter_eq_sum_distinctEig` to polynomial
evaluations $p(\lambda_i)$. -/
theorem card_adjEigenvalues_eval_filter_eq_sum_distinctEig (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ[X]) (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card V) | P (p.eval (G.adjEigenvalues i))} =
      ∑ j with P (p.eval (distinctEig G j)), distinctEigMult G j :=
  card_adjEigenvalues_filter_eq_sum_distinctEig G (fun x ↦ P (p.eval x))

/-- Summing $p(\lambda_i)$ over all eigenvalues with multiplicity equals summing
$m_j \, p(\theta_j)$ over the distinct eigenvalues. -/
theorem sum_eval_adjEigenvalues_eq_sum_distinctEig (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : ℝ[X]) :
    ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) =
      ∑ j : Fin (numDistinctEigenvalues G),
        (distinctEigMult G j : ℝ) * p.eval (distinctEig G j) := by
  simpa [nsmul_eq_mul] using sum_adjEigenvalues_fun_eq_sum_distinctEig G (fun x ↦ p.eval x)

end DistinctSpectrum

/-! ### 2. Coefficient Polynomials $\mathbb{R}_k[x]$ (Section 2.1) -/

section CoeffPoly

/-- The real polynomial $\sum_{i=0}^k a_i x^i \in \mathbb{R}_k[x]$ determined by a coefficient
vector $a : \mathrm{Fin}\,(k + 1) \to \mathbb{R}$. -/
noncomputable def coeffPoly {k : ℕ} (a : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (k + 1), Polynomial.C (a i) * Polynomial.X ^ i.1

/-- Definitional unfolding of `coeffPoly`. -/
theorem coeffPoly_def {k : ℕ} (a : Fin (k + 1) → ℝ) :
    coeffPoly a = ∑ i : Fin (k + 1), Polynomial.C (a i) * Polynomial.X ^ i.1 := rfl

/-- Coefficient extraction for `coeffPoly`: the $i$-th coefficient is `a i`, and all
coefficients of degree $> k$ vanish. -/
@[simp, grind =]
theorem coeff_coeffPoly {k : ℕ} (a : Fin (k + 1) → ℝ) (n : ℕ) :
    (coeffPoly a).coeff n = if h : n < k + 1 then a ⟨n, h⟩ else 0 := by
  rw [coeffPoly_def]
  change (Polynomial.lcoeff ℝ n) (∑ i : Fin (k + 1), Polynomial.C (a i) * Polynomial.X ^ i.1) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · refine (Finset.sum_eq_single ⟨n, hn⟩ ?_ ?_).trans (by simp)
    · intro i _ hne
      have hval : n ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hval : n ≠ i.1 := by omega
    simp [hval]

/-- Every polynomial `coeffPoly a` for `a : Fin (k + 1) → ℝ` has degree at most $k$. -/
theorem coeffPoly_natDegree_le {k : ℕ} (a : Fin (k + 1) → ℝ) :
    (coeffPoly a).natDegree ≤ k := by
  rw [coeffPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (by simp only [Polynomial.natDegree_X_pow]; exact Nat.lt_succ_iff.mp i.2)

/-- Scalar evaluation of `coeffPoly a` at $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem eval_coeffPoly {k : ℕ} (a : Fin (k + 1) → ℝ) (x : ℝ) :
    (coeffPoly a).eval x = ∑ i : Fin (k + 1), a i * x ^ i.1 := by
  rw [coeffPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Diagonal evaluation of `coeffPoly a` at the adjacency matrix `G.adjMatrix ℝ`. -/
@[simp, grind =]
theorem aeval_adjMatrix_coeffPoly_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (a : Fin (k + 1) → ℝ) (v : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) v v =
      ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v := by
  rw [coeffPoly_def, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul]

/-- Every real polynomial of degree at most $k$ is of the form `coeffPoly a` for a coefficient
vector $a : \mathrm{Fin}\,(k + 1) \to \mathbb{R}$. -/
theorem exists_coeffPoly_eq_of_natDegree_le {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    ∃ a : Fin (k + 1) → ℝ, coeffPoly a = p := by
  refine ⟨fun i ↦ p.coeff i.1, ?_⟩
  ext n
  rw [coeff_coeffPoly]
  split_ifs with hn
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_lt.mp hn))).symm

end CoeffPoly

/-! ### 3. Section 1 & 2 Spectral Theorems -/

section SpectralTheorems

variable {V : Type*} [Fintype V]

/-- Basic relation between distance-$k$ chromatic and independence numbers:
$|V| / \alpha_k(G) \le \chi_k(G)$. -/
theorem alpha_chi_relation [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    (Fintype.card V : ℝ) / (G.distIndepNum k : ℝ) ≤ ((G.distChromaticNum k).toNat : ℝ) :=
  G.card_div_distIndepNum_le_toNat_distChromaticNum k

variable [DecidableEq V]

/-- **Abiad–Coutinho–Fiol (2019) inertia-type bound**: for every nonempty finite simple graph $G$
and real polynomial $p$ of degree at most $k$,
$\alpha_k(G) \le \min\{|\{i : w(p) \le p(\lambda_i)\}|, |\{i : p(\lambda_i) \le W(p)\}|\}$. -/
theorem inertia_bound_alpha [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    G.distIndepNum k ≤
      min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} :=
  G.distIndepNum_le_inertia_poly hp

/-- Specialization of the inertia-type bound on $\alpha_k(G)$ to $k$-partially walk-regular
graphs, where every diagonal entry equals the spectral average $\frac{1}{n}\sum_i p(\lambda_i)$.
-/
theorem inertia_bound_alpha_of_isPartiallyWalkRegular [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]}
    (hp : p.natDegree ≤ k) :
    G.distIndepNum k ≤
      min #{i : Fin (Fintype.card V) |
            (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) / (Fintype.card V : ℝ) ≤
              p.eval (G.adjEigenvalues i)}
          #{i : Fin (Fintype.card V) |
            p.eval (G.adjEigenvalues i) ≤
              (∑ j : Fin (Fintype.card V), p.eval (G.adjEigenvalues j)) /
                (Fintype.card V : ℝ)} :=
  hG.distIndepNum_le_inertia_poly hp

/-- **First inertia-type lower bound on $\chi_k(G)$**: combining $\chi_k(G) \ge |V|/\alpha_k(G)$
with the inertia-type upper bound on $\alpha_k(G)$. -/
theorem first_inertia_bound_chi [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (Fintype.card V : ℝ) /
      ((min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
            #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} : ℕ) :
          ℝ) ≤
      ((G.distChromaticNum k).toNat : ℝ) :=
  G.le_distChromaticNum_of_inertia_poly hp

private lemma card_adjEigenvalues_eval_neg_pos_of_sum_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ[X]}
    (hsum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0)
    (hpos : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)}) :
    0 < #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} := by
  by_contra hzero
  rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hzero
  have hnonneg : ∀ i : Fin (Fintype.card V), 0 ≤ p.eval (G.adjEigenvalues i) := fun i ↦ by
    by_contra hlt
    push Not at hlt
    have hmem : i ∈ Finset.univ.filter fun j ↦ p.eval (G.adjEigenvalues j) < 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [hzero] at hmem
    exact Finset.notMem_empty i hmem
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hsum
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  exact (Finset.mem_filter.mp hi₀).2.ne' (hall0 i₀ (Finset.mem_univ i₀))

/-- **Second inertia-type lower bound on $\chi_k(G)$** (Abiad–Coutinho–Fiol–Nogueira–Srinivasan
2020): for a nonempty $k$-partially walk-regular graph $G$ and real polynomial $p$ of degree at
most $k$ with $\sum_i p(\lambda_i) = 0$ and $n_+(p) = |\{i : p(\lambda_i) > 0\}| > 0$,
$1 + \max(n_-(p)/n_+(p),\, n_+(p)/n_-(p)) \le \chi_k(G)$. -/
theorem second_inertia_bound_chi [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsPartiallyWalkRegular k) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    (hsum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0)
    (hpos : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)}) :
    1 + max
      ((#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) /
        (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ)) ≤
      ((G.distChromaticNum k).toNat : ℝ) := by
  have hneg := card_adjEigenvalues_eval_neg_pos_of_sum_eq_zero G hsum hpos
  rw [G.distChromaticNum_def k]
  exact G.le_toNat_chromaticNumber_graphPower_of_const_diag hp
    (fun u v ↦ hG.aeval_apply_diag_eq hp u v) hsum hpos hneg

end SpectralTheorems

/-! ### 4. Original MILP Formulations (Sections 2.2 and 2.3) -/

section OriginalMilp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the vertex-dependent MILP formulation for $\alpha_k(G)$ indexed by a
distinguished vertex $u \in V$, big-$M$ constant $M$, and tolerance $\varepsilon$. -/
def IsFeasibleMilp1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ) (u : V)
    (a : Fin (k + 1) → ℝ) (b : Fin (numDistinctEigenvalues G) → ℝ) : Prop :=
  (∀ v : V, v ≠ u → 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) ∧
    (∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) u u = 0) ∧
    (∀ j : Fin (numDistinctEigenvalues G),
      (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * b j + ε ≤ 0) ∧
    (∀ j : Fin (numDistinctEigenvalues G), b j = 0 ∨ b j = 1)

/-- Definitional characterization of `IsFeasibleMilp1`. -/
theorem isFeasibleMilp1_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ) (u : V)
    (a : Fin (k + 1) → ℝ) (b : Fin (numDistinctEigenvalues G) → ℝ) :
    IsFeasibleMilp1 G k M ε u a b ↔
      (∀ v : V, v ≠ u → 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) ∧
        (∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) u u = 0) ∧
        (∀ j : Fin (numDistinctEigenvalues G),
          (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * b j + ε ≤ 0) ∧
        (∀ j : Fin (numDistinctEigenvalues G), b j = 0 ∨ b j = 1) :=
  Iff.rfl

/-- Integer objective value $\mathbf{m}^\top \mathbf{b}$ for a binary assignment
$b : \mathrm{Fin}\,(G.\mathrm{numDistinctEigenvalues}) \to \mathbb{R}$. -/
noncomputable def milp1Obj (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin (numDistinctEigenvalues G) → ℝ) : ℕ :=
  ∑ j : Fin (numDistinctEigenvalues G), if b j = 1 then distinctEigMult G j else 0

/-- Definitional unfolding of `milp1Obj`. -/
theorem milp1Obj_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin (numDistinctEigenvalues G) → ℝ) :
    milp1Obj G b =
      ∑ j : Fin (numDistinctEigenvalues G), if b j = 1 then distinctEigMult G j else 0 := rfl

/-- `G.milp1Obj b` never exceeds $|V|$. -/
theorem milp1Obj_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : Fin (numDistinctEigenvalues G) → ℝ) :
    milp1Obj G b ≤ Fintype.card V := by
  rw [milp1Obj_def, ← sum_distinctEigMult G]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs <;> simp

/-- For any $\{0, 1\}$-valued vector $b$, `(G.milp1Obj b : ℝ) = ∑ j, m_j * b_j`. -/
theorem milp1Obj_coe_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {b : Fin (numDistinctEigenvalues G) → ℝ}
    (hb : ∀ j : Fin (numDistinctEigenvalues G), b j = 0 ∨ b j = 1) :
    (milp1Obj G b : ℝ) =
      ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j := by
  rw [milp1Obj_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hb j with hj0 | hj1
  · simp [hj0]
  · simp [hj1]

/-- Optimal value of the vertex-dependent MILP for $\alpha_k(G)$ at vertex $u$ in `WithTop ℕ`
(evaluating to `⊤` when infeasible). -/
noncomputable def milp1Opt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ)
    (u : V) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ a b, IsFeasibleMilp1 G k M ε u a b ∧ (milp1Obj G b : WithTop ℕ) = x}

/-- Definitional unfolding of `milp1Opt`. -/
theorem milp1Opt_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ) (u : V) :
    milp1Opt G k M ε u =
      sInf {x : WithTop ℕ |
        ∃ a b, IsFeasibleMilp1 G k M ε u a b ∧ (milp1Obj G b : WithTop ℕ) = x} := rfl

/-- Any feasible solution of `IsFeasibleMilp1` bounds `milp1Opt` from above. -/
theorem milp1Opt_le_of_isFeasible (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {M ε : ℝ}
    {u : V} {a : Fin (k + 1) → ℝ} {b : Fin (numDistinctEigenvalues G) → ℝ}
    (h : IsFeasibleMilp1 G k M ε u a b) :
    milp1Opt G k M ε u ≤ milp1Obj G b := by
  rw [milp1Opt_def]
  exact sInf_le ⟨a, b, h, rfl⟩

/-- `G.milp1Opt k M ε u = ⊤` if and only if no feasible solution exists at vertex $u$. -/
theorem milp1Opt_eq_top_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ) (u : V) :
    milp1Opt G k M ε u = ⊤ ↔ ¬ ∃ a b, IsFeasibleMilp1 G k M ε u a b := by
  rw [milp1Opt_def, sInf_eq_top]
  exact ⟨fun h ⟨a, b, hab⟩ ↦ WithTop.natCast_ne_top _ (h _ ⟨a, b, hab, rfl⟩),
    fun h _ ⟨a, b, hab, _⟩ ↦ (h ⟨a, b, hab⟩).elim⟩

/-- Whenever `G.milp1Opt k M ε u ≠ ⊤`, the minimum is attained by a feasible solution `(a, b)`. -/
theorem exists_isFeasibleMilp1_eq_milp1Opt (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {M ε : ℝ} {u : V} (hne : milp1Opt G k M ε u ≠ ⊤) :
    ∃ a b, IsFeasibleMilp1 G k M ε u a b ∧ (milp1Obj G b : WithTop ℕ) = milp1Opt G k M ε u := by
  have hex : ∃ a b, IsFeasibleMilp1 G k M ε u a b := by
    by_contra hno; exact hne ((milp1Opt_eq_top_iff G k M ε u).mpr hno)
  obtain ⟨a₀, b₀, hab₀⟩ := hex
  obtain ⟨a, b, hab, hmin⟩ := Nat.sInf_mem (s := {n | ∃ a b, IsFeasibleMilp1 G k M ε u a b ∧
    milp1Obj G b = n}) ⟨milp1Obj G b₀, a₀, b₀, hab₀, rfl⟩
  refine ⟨a, b, hab, le_antisymm ?_ (milp1Opt_le_of_isFeasible G hab)⟩
  rw [milp1Opt_def]
  refine le_sInf fun x ⟨a', b', ha'b', hx⟩ ↦ ?_
  rw [← hx, hmin]
  exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨a', b', ha'b', rfl⟩)

private lemma milp1_card_nonneg_le_obj (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {M ε : ℝ} (hε : 0 < ε) (a : Fin (k + 1) → ℝ) (b : Fin (numDistinctEigenvalues G) → ℝ)
    (hspec : ∀ j : Fin (numDistinctEigenvalues G),
      (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * b j + ε ≤ 0)
    (hb : ∀ j : Fin (numDistinctEigenvalues G), b j = 0 ∨ b j = 1) :
    #{i : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues i)} ≤
      milp1Obj G b := by
  have hb_of_nonneg : ∀ j : Fin (numDistinctEigenvalues G),
      0 ≤ (coeffPoly a).eval (distinctEig G j) → b j = 1 := fun j hj ↦ by
    have hcon := hspec j
    rw [← eval_coeffPoly a (distinctEig G j)] at hcon
    rcases hb j with hj0 | hj1
    · rw [hj0, mul_zero, sub_zero] at hcon; linarith
    · exact hj1
  rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ 0 ≤ x),
    milp1Obj_def, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hpj hbj
  · exact le_rfl
  · exact (hbj (hb_of_nonneg j hpj)).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- Validity of the vertex-dependent MILP: every feasible solution with $0 < \varepsilon$ yields
an upper bound $\alpha_k(G) \le \mathbf{m}^\top \mathbf{b}$. -/
theorem distIndepNum_le_milp1Obj_of_isFeasible [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {M ε : ℝ} (hε : 0 < ε) {u : V}
    {a : Fin (k + 1) → ℝ} {b : Fin (numDistinctEigenvalues G) → ℝ}
    (h : IsFeasibleMilp1 G k M ε u a b) :
    G.distIndepNum k ≤ milp1Obj G b := by
  rcases (isFeasibleMilp1_def G k M ε u a b).mp h with ⟨hother, hu, hspec, hb⟩
  let p : ℝ[X] := coeffPoly a
  have hdiagMin0 : 0 ≤ G.diagMin p := (G.le_diagMin_iff).mpr fun v ↦ by
    rw [aeval_adjMatrix_coeffPoly_diag]
    by_cases hvu : v = u
    · subst hvu; exact le_of_eq hu.symm
    · exact hother v hvu
  have hmin : min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} ≤
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} :=
    (min_le_left _ _).trans (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hdiagMin0.trans hi)
  exact ((inertia_bound_alpha G (coeffPoly_natDegree_le a)).trans hmin).trans
    (milp1_card_nonneg_le_obj G hε a b hspec hb)

/-- Every vertex-dependent MILP optimal value bounds $\alpha_k(G)$ from above when
$0 < \varepsilon$. -/
theorem distIndepNum_le_milp1Opt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (M : ℝ) {ε : ℝ} (hε : 0 < ε) (u : V) :
    (G.distIndepNum k : WithTop ℕ) ≤ milp1Opt G k M ε u := by
  by_cases htop : milp1Opt G k M ε u = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨a, b, hab, hobj⟩ := exists_isFeasibleMilp1_eq_milp1Opt G htop
    rw [← hobj]
    exact WithTop.coe_le_coe.mpr (distIndepNum_le_milp1Obj_of_isFeasible G hε hab)

/-- Feasibility predicate for the original fixed-$\ell$ MILP formulation for the second
inertia-type lower bound on $\chi_k(G)$. -/
def IsFeasibleMilpChi1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ) (l : ℕ)
    (a : Fin (k + 1) → ℝ) (b c : Fin (numDistinctEigenvalues G) → ℝ) : Prop :=
  (∑ j : Fin (numDistinctEigenvalues G),
      (distinctEigMult G j : ℝ) * (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) = 0) ∧
    (∀ j : Fin (numDistinctEigenvalues G),
      (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * b j + ε ≤ 0) ∧
    (∀ j : Fin (numDistinctEigenvalues G),
      (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * c j ≤ 0) ∧
    (∀ j : Fin (numDistinctEigenvalues G),
      0 ≤ (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) + M * (1 - c j) - ε) ∧
    (∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * c j = (l : ℝ)) ∧
    (∀ j : Fin (numDistinctEigenvalues G), (b j = 0 ∨ b j = 1) ∧ (c j = 0 ∨ c j = 1))

/-- Definitional characterization of `IsFeasibleMilpChi1`. -/
theorem isFeasibleMilpChi1_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ)
    (l : ℕ) (a : Fin (k + 1) → ℝ) (b c : Fin (numDistinctEigenvalues G) → ℝ) :
    IsFeasibleMilpChi1 G k M ε l a b c ↔
      (∑ j : Fin (numDistinctEigenvalues G),
          (distinctEigMult G j : ℝ) * (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) = 0) ∧
        (∀ j : Fin (numDistinctEigenvalues G),
          (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * b j + ε ≤ 0) ∧
        (∀ j : Fin (numDistinctEigenvalues G),
          (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * c j ≤ 0) ∧
        (∀ j : Fin (numDistinctEigenvalues G),
          0 ≤ (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) + M * (1 - c j) - ε) ∧
        (∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * c j = (l : ℝ)) ∧
        (∀ j : Fin (numDistinctEigenvalues G), (b j = 0 ∨ b j = 1) ∧ (c j = 0 ∨ c j = 1)) :=
  Iff.rfl

/-- Objective value $1 + (|V| - \mathbf{m}^\top \mathbf{b}) / \ell$ of the fixed-$\ell$ MILP for
$\chi_k(G)$. -/
noncomputable def milpChi1Obj (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ)
    (b : Fin (numDistinctEigenvalues G) → ℝ) : ℝ :=
  1 + ((Fintype.card V : ℝ) -
    ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j) / (l : ℝ)

/-- Definitional unfolding of `milpChi1Obj`. -/
theorem milpChi1Obj_def (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℕ)
    (b : Fin (numDistinctEigenvalues G) → ℝ) :
    milpChi1Obj G l b =
      1 + ((Fintype.card V : ℝ) -
        ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j) / (l : ℝ) := rfl

private lemma finite_sSup_mem {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sSup S ∈ S := by
  let F : Finset ℝ := hfin.toFinset
  have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty hfin).mpr hne
  have hmax : IsGreatest S (F.max' hFne) :=
    ⟨hfin.mem_toFinset.mp (Finset.max'_mem F hFne),
      fun x hx ↦ Finset.le_max' F x (hfin.mem_toFinset.mpr hx)⟩
  rw [hmax.csSup_eq]
  exact hmax.1

private lemma le_finite_withBot_ite {S : Set ℝ} (hfin : S.Finite) {r : ℝ} (hr : r ∈ S) :
    (r : WithBot ℝ) ≤
      @ite (WithBot ℝ) S.Nonempty (Classical.propDecidable _) ((sSup S : ℝ) : WithBot ℝ) ⊥ := by
  split_ifs with hne
  · exact WithBot.coe_le_coe.mpr (le_csSup hfin.bddAbove hr)
  · exact (hne ⟨r, hr⟩).elim

private lemma finite_withBot_ite_eq_bot_iff (S : Set ℝ) :
    @ite (WithBot ℝ) S.Nonempty (Classical.propDecidable _) ((sSup S : ℝ) : WithBot ℝ) ⊥ = ⊥ ↔
      ¬ S.Nonempty := by
  split_ifs with hne
  · exact ⟨fun h ↦ (WithBot.coe_ne_bot h).elim, fun hno ↦ (hno hne).elim⟩
  · exact ⟨fun _ ↦ hne, fun _ ↦ rfl⟩

private lemma exists_mem_finite_withBot_ite {S : Set ℝ} (hfin : S.Finite)
    (hne : @ite (WithBot ℝ) S.Nonempty (Classical.propDecidable _)
      ((sSup S : ℝ) : WithBot ℝ) ⊥ ≠ ⊥) :
    ∃ r ∈ S, (r : WithBot ℝ) =
      @ite (WithBot ℝ) S.Nonempty (Classical.propDecidable _) ((sSup S : ℝ) : WithBot ℝ) ⊥ := by
  have hS : S.Nonempty := by
    by_contra hempty
    exact hne ((finite_withBot_ite_eq_bot_iff S).mpr hempty)
  refine ⟨sSup S, finite_sSup_mem hfin hS, ?_⟩
  split_ifs
  rfl

private lemma milpChi1ObjSet_finite (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (M ε : ℝ) (l : ℕ) :
    {r : ℝ | ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c ∧ milpChi1Obj G l b = r}.Finite := by
  let F : Finset ℝ := (Finset.range (Fintype.card V + 1)).image
    fun m : ℕ ↦ 1 + ((Fintype.card V : ℝ) - (m : ℝ)) / (l : ℝ)
  refine F.finite_toSet.subset ?_
  rintro r ⟨a, b, c, hfeas, rfl⟩
  have hb := ((isFeasibleMilpChi1_def G k M ε l a b c).mp hfeas).2.2.2.2.2
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨milp1Obj G b, Finset.mem_range.mpr (Nat.lt_succ_of_le (milp1Obj_le_card G b)), ?_⟩
  rw [milp1Obj_coe_eq G fun j ↦ (hb j).1, milpChi1Obj_def]

/-- Optimal value of the fixed-$\ell$ MILP for $\chi_k(G)$ in `WithBot ℝ` (evaluating to `⊥` when
infeasible). -/
noncomputable def milpChi1Opt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ)
    (l : ℕ) : WithBot ℝ :=
  @ite (WithBot ℝ)
    ({r : ℝ | ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c ∧ milpChi1Obj G l b = r}.Nonempty)
    (Classical.propDecidable _)
    ((sSup {r : ℝ | ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c ∧ milpChi1Obj G l b = r} : ℝ) :
      WithBot ℝ)
    ⊥

/-- Definitional unfolding of `milpChi1Opt`. -/
theorem milpChi1Opt_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ) (l : ℕ) :
    milpChi1Opt G k M ε l =
      @ite (WithBot ℝ)
        ({r : ℝ | ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c ∧ milpChi1Obj G l b = r}.Nonempty)
        (Classical.propDecidable _)
        ((sSup {r : ℝ |
          ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c ∧ milpChi1Obj G l b = r} : ℝ) :
          WithBot ℝ)
        ⊥ := rfl

/-- Any feasible solution of `IsFeasibleMilpChi1` bounds `milpChi1Opt` from below. -/
theorem le_milpChi1Opt_of_isFeasible (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {M ε : ℝ}
    {l : ℕ} {a : Fin (k + 1) → ℝ} {b c : Fin (numDistinctEigenvalues G) → ℝ}
    (h : IsFeasibleMilpChi1 G k M ε l a b c) :
    (milpChi1Obj G l b : WithBot ℝ) ≤ milpChi1Opt G k M ε l := by
  rw [milpChi1Opt_def]
  exact le_finite_withBot_ite (milpChi1ObjSet_finite G k M ε l) ⟨a, b, c, h, rfl⟩

/-- `G.milpChi1Opt k M ε l = ⊥` if and only if the fixed-$\ell$ MILP is infeasible. -/
theorem milpChi1Opt_eq_bot_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (M ε : ℝ)
    (l : ℕ) :
    milpChi1Opt G k M ε l = ⊥ ↔ ¬ ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c := by
  rw [milpChi1Opt_def, finite_withBot_ite_eq_bot_iff]
  exact ⟨fun h ⟨a, b, c, habc⟩ ↦ h ⟨milpChi1Obj G l b, a, b, c, habc, rfl⟩,
    fun h ⟨_, a, b, c, habc, _⟩ ↦ h ⟨a, b, c, habc⟩⟩

/-- Whenever `G.milpChi1Opt k M ε l ≠ ⊥`, the maximum is attained by a feasible solution
`(a, b, c)`. -/
theorem exists_isFeasibleMilpChi1_eq_milpChi1Opt (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {M ε : ℝ} {l : ℕ} (hne : milpChi1Opt G k M ε l ≠ ⊥) :
    ∃ a b c, IsFeasibleMilpChi1 G k M ε l a b c ∧
      (milpChi1Obj G l b : WithBot ℝ) = milpChi1Opt G k M ε l := by
  rw [milpChi1Opt_def] at hne ⊢
  obtain ⟨_, ⟨a, b, c, habc, rfl⟩, hobj⟩ :=
    exists_mem_finite_withBot_ite (milpChi1ObjSet_finite G k M ε l) hne
  exact ⟨a, b, c, habc, hobj⟩

/-- Validity of the fixed-$\ell$ MILP for $\chi_k(G)$: every feasible solution with $1 \le \ell$,
$0 < \varepsilon$, and $k$-partial walk-regularity gives a valid lower bound on $\chi_k(G)$. -/
theorem milpChi1Obj_le_distChromaticNum_of_isFeasible [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {M ε : ℝ} {l : ℕ} (hl : 1 ≤ l) (hε : 0 < ε)
    (hG : G.IsPartiallyWalkRegular k) {a : Fin (k + 1) → ℝ}
    {b c : Fin (numDistinctEigenvalues G) → ℝ} (h : IsFeasibleMilpChi1 G k M ε l a b c) :
    milpChi1Obj G l b ≤ ((G.distChromaticNum k).toNat : ℝ) := by
  rcases (isFeasibleMilpChi1_def G k M ε l a b c).mp h with
    ⟨htr, hcon_b, hcon_c1, hcon_c2, hsum_c, hbin⟩
  let p : ℝ[X] := coeffPoly a
  have hp_sum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 := by
    rw [sum_eval_adjEigenvalues_eq_sum_distinctEig G p]
    simpa [p, eval_coeffPoly] using htr
  have hcj_iff : ∀ j, c j = 1 ↔ 0 < p.eval (distinctEig G j) := fun j ↦ by
    have h1 := hcon_c1 j
    have h2 := hcon_c2 j
    rw [← eval_coeffPoly a (distinctEig G j)] at h1 h2
    rcases (hbin j).2 with hc0 | hc1
    · exact ⟨fun h ↦ by exfalso; linarith, fun hp ↦ by
        exfalso; rw [hc0, mul_zero, sub_zero] at h1; linarith⟩
    · exact ⟨fun _ ↦ by rw [hc1, sub_self, mul_zero, add_zero] at h2; linarith, fun _ ↦ hc1⟩
  have hl_eq : (l : ℝ) =
      (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) := by
    rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 < x),
      Nat.cast_sum, Finset.sum_filter, ← hsum_c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpos : 0 < p.eval (distinctEig G j)
    · simp [hpos, (hcj_iff j).mpr hpos]
    · have hc0 : c j = 0 := ((hbin j).2).resolve_right fun hc1 ↦ hpos ((hcj_iff j).mp hc1)
      simp [hpos, hc0]
  have hpos_card : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} :=
    Nat.cast_pos.mp (hl_eq ▸ Nat.cast_pos.mpr hl)
  have hnum_le : (Fintype.card V : ℝ) -
      ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j ≤
      (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) := by
    have hcard : (Fintype.card V : ℝ) = ∑ j, (distinctEigMult G j : ℝ) := by
      exact_mod_cast (sum_distinctEigMult G).symm
    rw [hcard, ← Finset.sum_sub_distrib,
      card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ x < 0),
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases (hbin j).1 with hb0 | hb1
    · have hcon := hcon_b j
      rw [← eval_coeffPoly a (distinctEig G j), hb0, mul_zero, sub_zero] at hcon
      simp [hb0, show p.eval (distinctEig G j) < 0 by linarith]
    · rw [hb1, mul_one, sub_self]; split_ifs <;> positivity
  have hbound := second_inertia_bound_chi G hG (coeffPoly_natDegree_le a) hp_sum hpos_card
  have hdiv_le : 1 + ((Fintype.card V : ℝ) -
      ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j) / (l : ℝ) ≤
      1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) := by
    have hpos_r : (0 : ℝ) < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} :=
      Nat.cast_pos.mpr hpos_card
    rw [← hl_eq]; gcongr
  rw [milpChi1Obj_def]
  exact hdiv_le.trans ((add_le_add le_rfl (le_max_left _ _)).trans hbound)

/-- Every feasible fixed-$\ell$ MILP optimum bounds $\chi_k(G)$ from below when $1 \le \ell$,
$0 < \varepsilon$, and $G$ is $k$-partially walk-regular. -/
theorem milpChi1Opt_le_distChromaticNum [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (M : ℝ) {ε : ℝ} {l : ℕ} (hl : 1 ≤ l) (hε : 0 < ε)
    (hG : G.IsPartiallyWalkRegular k) :
    milpChi1Opt G k M ε l ≤ (((G.distChromaticNum k).toNat : ℝ) : WithBot ℝ) := by
  by_cases hbot : milpChi1Opt G k M ε l = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨a, b, c, habc, hobj⟩ := exists_isFeasibleMilpChi1_eq_milpChi1Opt G hbot
    rw [← hobj, WithBot.coe_le_coe]
    exact milpChi1Obj_le_distChromaticNum_of_isFeasible G hl hε hG habc

end OriginalMilp

/-! ### 5. Optimization Problems $\mu_k(G)$ and $\nu_k(G)$ (Section 4) -/

section OptimizationProblems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The polynomial-inertia optimization problem $\mu_k(G)$ (`\textsc{Poly-Inertia}_\alpha(G, k)`):
the minimum of $|\{i : p(\lambda_i) \ge 0\}|$ over all polynomials $p \in \mathbb{R}_k[x]$
satisfying $(p(A_G))_{vv} \ge 0$ for all $v \in V$. -/
noncomputable def alphaInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ p : ℝ[X],
    p.natDegree ≤ k ∧
    (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ∧
    #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} = m}

/-- Definitional unfolding of `alphaInertiaPolyOpt`. -/
theorem alphaInertiaPolyOpt_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaInertiaPolyOpt G k =
      sInf {m : ℕ | ∃ p : ℝ[X],
        p.natDegree ≤ k ∧
        (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ∧
        #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} = m} := rfl

private lemma alphaInertiaPolyOpt_set_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    {m : ℕ | ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ∧
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} = m}.Nonempty :=
  ⟨Fintype.card V, 0, by simp, fun v ↦ by simp, by simp⟩

/-- Any admissible polynomial $p \in \mathbb{R}_k[x]$ with nonnegative diagonal entries yields an
upper bound on `G.alphaInertiaPolyOpt k`. -/
theorem alphaInertiaPolyOpt_le (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k)
    (hp_diag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) :
    alphaInertiaPolyOpt G k ≤ #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} := by
  rw [alphaInertiaPolyOpt_def]
  exact Nat.sInf_le ⟨p, hp_deg, hp_diag, rfl⟩

/-- `G.alphaInertiaPolyOpt k` never exceeds $|V|$. -/
theorem alphaInertiaPolyOpt_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaInertiaPolyOpt G k ≤ Fintype.card V := by
  simpa using alphaInertiaPolyOpt_le G (k := k) (p := 0) (by simp) (fun v ↦ by simp)

/-- There exists an admissible polynomial $p \in \mathbb{R}_k[x]$ attaining
`G.alphaInertiaPolyOpt k`. -/
theorem exists_poly_eq_alphaInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ∧
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} =
        alphaInertiaPolyOpt G k := by
  rw [alphaInertiaPolyOpt_def]
  exact Nat.sInf_mem (alphaInertiaPolyOpt_set_nonempty G k)

/-- The polynomial-inertia optimum $\mu_k(G)$ is a valid upper bound on $\alpha_k(G)$. -/
theorem distIndepNum_le_alphaInertiaPolyOpt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    G.distIndepNum k ≤ alphaInertiaPolyOpt G k := by
  obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G k
  have hdiagMin0 : 0 ≤ G.diagMin p := (G.le_diagMin_iff).mpr hp_diag
  have hmin : min #{i : Fin (Fintype.card V) | G.diagMin p ≤ p.eval (G.adjEigenvalues i)}
      #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) ≤ G.diagMax p} ≤
      #{i : Fin (Fintype.card V) | 0 ≤ p.eval (G.adjEigenvalues i)} :=
    (min_le_left _ _).trans (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hdiagMin0.trans hi)
  exact ((inertia_bound_alpha G hp_deg).trans hmin).trans_eq hp_card

/-- Equivalence between the vertex-dependent MILP family (`milp1Opt`) and
`G.alphaInertiaPolyOpt k`: for every $M > 0$, there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0)$, the minimum of `G.milp1Opt k M ε u` over $u \in V$ equals
`G.alphaInertiaPolyOpt k`. -/
theorem exists_eps_milp1Opt_eq_alphaInertiaPolyOpt [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ milp1Opt G k M ε u) =
        (alphaInertiaPolyOpt G k : WithTop ℕ) := by
  obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G k
  let γ : ℝ := G.diagMin p
  obtain ⟨u, hu_eq⟩ := G.exists_eq_diagMin p
  have hγ_nonneg : 0 ≤ γ := (G.le_diagMin_iff).mpr hp_diag
  let q₀ : ℝ[X] := p - Polynomial.C γ
  have hq₀_deg : q₀.natDegree ≤ k :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hp_deg (by simp))
  have hq₀_diag : ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) q₀) v v := fun v ↦ by
    simp only [q₀, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_nonneg]
    exact G.diagMin_le p v
  have hq₀_u : (Polynomial.aeval (G.adjMatrix ℝ) q₀) u u = 0 := by
    simp only [q₀, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_eq_zero]
    exact hu_eq
  have hq₀_card : #{i : Fin (Fintype.card V) | 0 ≤ q₀.eval (G.adjEigenvalues i)} ≤
      alphaInertiaPolyOpt G k := by
    rw [← hp_card]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₀, Polynomial.eval_sub,
      Polynomial.eval_C, sub_nonneg] at hi ⊢
    exact hγ_nonneg.trans hi
  let S : ℝ := 1 + ∑ j : Fin (numDistinctEigenvalues G), |q₀.eval (distinctEig G j)|
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let t : ℝ := M / (2 * S)
  have ht_pos : 0 < t := div_pos hM (by linarith)
  have htq_le : ∀ j, t * q₀.eval (distinctEig G j) ≤ M / 2 := fun j ↦ by
    have hj_le : q₀.eval (distinctEig G j) ≤ S :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun j' ↦ |q₀.eval (distinctEig G j')|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (by dsimp only [S]; linarith))
    calc t * q₀.eval (distinctEig G j) ≤ t * S := mul_le_mul_of_nonneg_left hj_le ht_pos.le
      _ = M / 2 := by dsimp only [t]; field_simp [hS_pos.ne']
  let negIdx : Finset (Fin (numDistinctEigenvalues G)) :=
    Finset.univ.filter fun j ↦ q₀.eval (distinctEig G j) < 0
  let ε₀ : ℝ :=
    if hN : negIdx.Nonempty then
      min (M / 2) (negIdx.inf' hN fun j ↦ t * (-q₀.eval (distinctEig G j)))
    else M / 2
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with hN
    · exact lt_min (by linarith) ((Finset.lt_inf'_iff hN).mpr fun j hj ↦
        mul_pos ht_pos (neg_pos.mpr (Finset.mem_filter.mp hj).2))
    · linarith
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ le_antisymm ?_ ?_⟩
  · have hε_lt : ε < ε₀ := hε.2
    obtain ⟨a, ha_eq⟩ := exists_coeffPoly_eq_of_natDegree_le
      ((Polynomial.natDegree_C_mul_le t q₀).trans hq₀_deg)
    let b : Fin (numDistinctEigenvalues G) → ℝ :=
      fun j ↦ if 0 ≤ q₀.eval (distinctEig G j) then 1 else 0
    have hfeas : IsFeasibleMilp1 G k M ε u a b := by
      refine ⟨fun v _ ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ by dsimp only [b]; split_ifs <;> simp⟩
      · rw [← aeval_adjMatrix_coeffPoly_diag, ha_eq]
        simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg ht_pos.le (hq₀_diag v)
      · rw [← aeval_adjMatrix_coeffPoly_diag, ha_eq]
        simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, hq₀_u, mul_zero]
      · rw [← eval_coeffPoly a (distinctEig G j), ha_eq]
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        by_cases hj : 0 ≤ q₀.eval (distinctEig G j)
        · have hεM2 : ε ≤ M / 2 := by
            dsimp only [ε₀] at hε_lt; split_ifs at hε_lt
            · exact hε_lt.le.trans (min_le_left _ _)
            · exact hε_lt.le
          have hb1 : b j = 1 := by simp [b, hj]
          have h1 := htq_le j
          rw [hb1, mul_one]; linarith
        · have hj_mem : j ∈ negIdx :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hj⟩
          have hN : negIdx.Nonempty := ⟨j, hj_mem⟩
          have hε_neg : ε ≤ t * (-q₀.eval (distinctEig G j)) := by
            dsimp only [ε₀] at hε_lt; simp only [hN, ↓reduceDIte] at hε_lt
            exact hε_lt.le.trans ((min_le_right _ _).trans (Finset.inf'_le _ hj_mem))
          have hb0 : b j = 0 := by simp [b, hj]
          rw [hb0, mul_zero, sub_zero]; linarith
    have hobj_le : milp1Obj G b ≤ alphaInertiaPolyOpt G k := by
      refine le_trans ?_ hq₀_card
      rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G q₀ (fun x ↦ 0 ≤ x), milp1Obj_def,
        Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : 0 ≤ q₀.eval (distinctEig G j) <;> simp [b, hj]
    exact (Finset.inf'_le (fun v ↦ milp1Opt G k M ε v) (Finset.mem_univ u)).trans
      ((milp1Opt_le_of_isFeasible G hfeas).trans (WithTop.coe_le_coe.mpr hobj_le))
  · refine Finset.le_inf' Finset.univ_nonempty (fun v ↦ milp1Opt G k M ε v) (fun v _ ↦ ?_)
    by_cases htop : milp1Opt G k M ε v = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨a, b, hab, hobj⟩ := exists_isFeasibleMilp1_eq_milp1Opt G htop
      rw [← hobj]
      rcases (isFeasibleMilp1_def G k M ε v a b).mp hab with ⟨hother, hv, hspec, hb⟩
      have hr_diag : ∀ w : V,
          0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) w w := fun w ↦ by
        rw [aeval_adjMatrix_coeffPoly_diag]
        by_cases hwv : w = v
        · subst hwv; exact le_of_eq hv.symm
        · exact hother w hwv
      exact_mod_cast (alphaInertiaPolyOpt_le G (coeffPoly_natDegree_le a) hr_diag).trans
        (milp1_card_nonneg_le_obj G hε.1 a b hspec hb)

private lemma chiInertiaPolySet_finite (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    {r : ℝ | ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
      0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ∧
      r = 1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ)}.Finite := by
  let F : Finset ℝ :=
    ((Finset.range (Fintype.card V + 1)) ×ˢ (Finset.Icc 1 (Fintype.card V))).image
      fun ab : ℕ × ℕ ↦ 1 + (ab.1 : ℝ) / (ab.2 : ℝ)
  refine F.finite_toSet.subset ?_
  rintro r ⟨p, _, _, hpos, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0},
      #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)}), ?_, rfl⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  refine ⟨Nat.lt_succ_of_le ?_, hpos, ?_⟩
  · simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card V)))
      (fun i ↦ p.eval (G.adjEigenvalues i) < 0)
  · simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card V)))
      (fun i ↦ 0 < p.eval (G.adjEigenvalues i))

/-- The polynomial-inertia optimization problem $\nu_k(G)$ (`\textsc{Poly-Inertia}_\chi(G, k)`):
the supremum in `WithBot ℝ` of $1 + n_-(p) / n_+(p)$ over all polynomials $p \in \mathbb{R}_k[x]$
satisfying $\sum_i p(\lambda_i) = 0$ and $n_+(p) > 0$. -/
noncomputable def chiInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    WithBot ℝ :=
  @ite (WithBot ℝ)
    ({r : ℝ | ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
      0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ∧
      r = 1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ)}.Nonempty)
    (Classical.propDecidable _)
    ((sSup {r : ℝ | ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
      0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ∧
      r = 1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ)} : ℝ) :
      WithBot ℝ)
    ⊥

/-- Definitional unfolding of `chiInertiaPolyOpt`. -/
theorem chiInertiaPolyOpt_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chiInertiaPolyOpt G k =
      @ite (WithBot ℝ)
        ({r : ℝ | ∃ p : ℝ[X],
          p.natDegree ≤ k ∧
          ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
          0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ∧
          r = 1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
            (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ)}.Nonempty)
        (Classical.propDecidable _)
        ((sSup {r : ℝ | ∃ p : ℝ[X],
          p.natDegree ≤ k ∧
          ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
          0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ∧
          r = 1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
            (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ)} : ℝ) :
          WithBot ℝ)
        ⊥ := rfl

/-- Any admissible trace-zero polynomial with $n_+(p) > 0$ yields a lower bound on
`G.chiInertiaPolyOpt k`. -/
theorem le_chiInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ k)
    (hp_sum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0)
    (hp_pos : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)}) :
    ((1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) : ℝ) :
        WithBot ℝ) ≤
      chiInertiaPolyOpt G k := by
  rw [chiInertiaPolyOpt_def]
  exact le_finite_withBot_ite (chiInertiaPolySet_finite G k) ⟨p, hp_deg, hp_sum, hp_pos, rfl⟩

/-- `G.chiInertiaPolyOpt k = ⊥` if and only if no trace-zero polynomial in $\mathbb{R}_k[x]$ has
$n_+(p) > 0$. -/
theorem chiInertiaPolyOpt_eq_bot_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chiInertiaPolyOpt G k = ⊥ ↔
      ¬ ∃ p : ℝ[X],
        p.natDegree ≤ k ∧
        ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
        0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} := by
  rw [chiInertiaPolyOpt_def, finite_withBot_ite_eq_bot_iff]
  exact ⟨fun h ⟨p, hp_deg, hp_sum, hp_pos⟩ ↦ h ⟨_, p, hp_deg, hp_sum, hp_pos, rfl⟩,
    fun h ⟨_, p, hp_deg, hp_sum, hp_pos, _⟩ ↦ h ⟨p, hp_deg, hp_sum, hp_pos⟩⟩

/-- Whenever `G.chiInertiaPolyOpt k ≠ ⊥`, the supremum is attained by an admissible polynomial
$p \in \mathbb{R}_k[x]$. -/
theorem exists_poly_eq_chiInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hne : chiInertiaPolyOpt G k ≠ ⊥) :
    ∃ p : ℝ[X],
      p.natDegree ≤ k ∧
      ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 ∧
      0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ∧
      ((1 + (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
          (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) : ℝ) :
          WithBot ℝ) =
        chiInertiaPolyOpt G k := by
  rw [chiInertiaPolyOpt_def] at hne ⊢
  obtain ⟨_, ⟨p, hp_deg, hp_sum, hp_pos, rfl⟩, hr⟩ :=
    exists_mem_finite_withBot_ite (chiInertiaPolySet_finite G k) hne
  exact ⟨p, hp_deg, hp_sum, hp_pos, hr⟩

/-- For $k \ge 1$, if $G$ has at least one edge then `G.chiInertiaPolyOpt k ≠ ⊥` (witnessed by
$p(X) = X$). -/
theorem chiInertiaPolyOpt_ne_bot_of_exists_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hadj : ∃ u v : V, G.Adj u v) :
    chiInertiaPolyOpt G k ≠ ⊥ := by
  have hpos : 0 < #{i : Fin (Fintype.card V) | 0 < Polynomial.X.eval (G.adjEigenvalues i)} := by
    by_contra hzero
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hzero
    have hnonpos : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ≤ 0 := fun i ↦ by
      by_contra hlt; push Not at hlt
      have hmem : i ∈ Finset.univ.filter fun j ↦ 0 < Polynomial.X.eval (G.adjEigenvalues j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hlt⟩
      rw [hzero] at hmem; exact Finset.notMem_empty i hmem
    have hneg0 : ∀ i, -G.adjEigenvalues i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hnonpos j)).mp
        (by rw [Finset.sum_neg_distrib, G.sum_adjEigenvalues_eq_zero, neg_zero])
        i (Finset.mem_univ i)
    have hsq_sum : ∑ i : Fin (Fintype.card V), (Polynomial.X ^ 2).eval (G.adjEigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [neg_eq_zero.mp (hneg0 i)]
    rw [← G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues (Polynomial.X ^ 2), Matrix.trace]
      at hsq_sum
    simp only [Matrix.diag_apply, map_pow, Polynomial.aeval_X, adjMatrix_sq_apply_self] at hsq_sum
    obtain ⟨u, v, huv⟩ := hadj
    have hdeg_pos : 0 < (G.degree u : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree u]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩)
    have hu0 : (G.degree u : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ Nat.cast_nonneg (G.degree w)).mp
        hsq_sum u (Finset.mem_univ u)
    linarith
  intro hbot
  exact (chiInertiaPolyOpt_eq_bot_iff G k).mp hbot
    ⟨Polynomial.X, by simpa using hk, by simpa using G.sum_adjEigenvalues_eq_zero, hpos⟩

/-- For any nonempty $k$-partially walk-regular graph $G$, $\nu_k(G) \le \chi_k(G)$. -/
theorem chiInertiaPolyOpt_le_distChromaticNum_of_isPartiallyWalkRegular [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsPartiallyWalkRegular k) :
    chiInertiaPolyOpt G k ≤ (((G.distChromaticNum k).toNat : ℝ) : WithBot ℝ) := by
  by_cases hbot : chiInertiaPolyOpt G k = ⊥
  · rw [hbot]; exact bot_le
  · obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ := exists_poly_eq_chiInertiaPolyOpt G hbot
    rw [← hp_eq, WithBot.coe_le_coe]
    exact (add_le_add le_rfl (le_max_left _ _)).trans
      (second_inertia_bound_chi G hG hp_deg hp_sum hp_pos)

end OptimizationProblems

/-! ### 6. Concrete `[Nontrivial]` Witnesses ($K_3$ and $C_4$) -/

section Witnesses

private lemma distinctEigenvaluesList_eq_of_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : Multiset ℝ} {l : List ℝ}
    (hr : G.spectrumMultiset = r) (hl_pair : l.Pairwise (· > ·))
    (hl_mem : ∀ θ : ℝ, θ ∈ l ↔ θ ∈ r) :
    distinctEigenvaluesList G = l := by
  have hl_nodup : l.Nodup := (hl_pair.imp (fun {a b} hab ↦ ne_of_gt hab)).nodup
  have hm_eq : (distinctEigenvaluesList G : Multiset ℝ) = (l : Multiset ℝ) := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr (distinctEigenvaluesList_nodup G))
      (Multiset.coe_nodup.mpr hl_nodup)]
    intro θ
    rw [Multiset.mem_coe, Multiset.mem_coe, mem_distinctEigenvaluesList_iff G, hr, hl_mem]
  exact (Multiset.coe_eq_coe.mp hm_eq).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (asymm h1 h2).elim)
    (distinctEigenvaluesList_pairwise_gt G) hl_pair

private lemma sum_distinctEig_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hn : numDistinctEigenvalues G = n) (f : ℝ → ℕ → ℕ) :
    ∑ j : Fin (numDistinctEigenvalues G), f (distinctEig G j) (distinctEigMult G j) =
      ∑ j : Fin n, f (distinctEig G ((finCongr hn).symm j))
        (distinctEigMult G ((finCongr hn).symm j)) :=
  (Fintype.sum_equiv (finCongr hn).symm _ _ fun _ ↦ rfl).symm

private lemma spectrumMultiset_completeGraph_fin_three :
    (completeGraph (Fin 3)).spectrumMultiset = ({2, -1, -1} : Multiset ℝ) := by
  have hsig : (completeGraph (Fin 3)).signedAdjCharpoly ℝ =
      -Polynomial.X ^ 3 + 3 * Polynomial.X + 2 := by
    have hmap := (completeGraph (Fin 3)).signedAdjCharpoly_map (Int.castRingHom ℝ)
    rw [signedAdjCharpoly_completeGraph_fin_three] at hmap
    simpa using hmap.symm
  have hchar : ((completeGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
    rw [(completeGraph (Fin 3)).charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly ℝ, hsig,
      Fintype.card_fin]
    simp only [map_ofNat, map_neg, map_one]; ring
  rw [spectrumMultiset_def, hchar, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  · simp only [Multiset.insert_eq_cons, two_nsmul, Multiset.singleton_add]
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))

/-- The strictly decreasing list of distinct eigenvalues of $K_3$ is `[2, -1]`. -/
theorem distinctEigenvaluesList_completeGraph_fin_three :
    distinctEigenvaluesList (completeGraph (Fin 3)) = [2, -1] := by
  refine distinctEigenvaluesList_eq_of_roots (completeGraph (Fin 3))
    spectrumMultiset_completeGraph_fin_three (by simp [List.pairwise_cons]; norm_num) fun θ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton]
  tauto

/-- Number of distinct eigenvalues of $K_3$: `2`. -/
@[simp]
theorem numDistinctEigenvalues_completeGraph_fin_three :
    numDistinctEigenvalues (completeGraph (Fin 3)) = 2 := by
  rw [numDistinctEigenvalues_def, distinctEigenvaluesList_completeGraph_fin_three]
  rfl

/-- Exact distinct eigenvalues of $K_3$: $\theta_0 = 2$ and $\theta_1 = -1$. -/
theorem distinctEig_completeGraph_fin_three
    (j : Fin (numDistinctEigenvalues (completeGraph (Fin 3)))) :
    distinctEig (completeGraph (Fin 3)) j = if j.1 = 0 then 2 else -1 := by
  simp only [distinctEig_def, distinctEigenvaluesList_completeGraph_fin_three]
  have hj : j.1 < 2 := by simpa [numDistinctEigenvalues_completeGraph_fin_three] using j.2
  rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact multiplicities of the distinct eigenvalues of $K_3$: $m_0 = 1$ and $m_1 = 2$. -/
theorem distinctEigMult_completeGraph_fin_three
    (j : Fin (numDistinctEigenvalues (completeGraph (Fin 3)))) :
    distinctEigMult (completeGraph (Fin 3)) j = if j.1 = 0 then 1 else 2 := by
  rw [distinctEigMult_def, eigenvalueMultiplicity_def, spectrumMultiset_completeGraph_fin_three,
    distinctEig_completeGraph_fin_three j]
  by_cases hj0 : j.1 = 0 <;>
    · simp only [hj0, ↓reduceIte, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]
      norm_num

private lemma card_eval_K3 (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card (Fin 3)) |
        P (Polynomial.X.eval ((completeGraph (Fin 3)).adjEigenvalues i))} =
      (if P 2 then 1 else 0) + (if P (-1) then 2 else 0) := by
  rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig (completeGraph (Fin 3)) Polynomial.X P,
    Finset.sum_filter,
    sum_distinctEig_cast _ numDistinctEigenvalues_completeGraph_fin_three
      (fun x m ↦ if P (Polynomial.X.eval x) then m else 0),
    Fin.sum_univ_two]
  simp only [distinctEig_completeGraph_fin_three, distinctEigMult_completeGraph_fin_three,
    finCongr_symm_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    Polynomial.eval_X]

/-- Exact value of $\mu_1(K_3) = 1$. -/
theorem alphaInertiaPolyOpt_completeGraph_fin_three_one :
    alphaInertiaPolyOpt (completeGraph (Fin 3)) 1 = 1 := by
  refine le_antisymm ?_ ?_
  · have hbound := alphaInertiaPolyOpt_le (completeGraph (Fin 3)) (k := 1) (p := Polynomial.X)
      (by simp) (fun v ↦ by simp)
    rw [card_eval_K3 (fun x ↦ 0 ≤ x)] at hbound
    have h0 : (0 : ℝ) ≤ 2 := by norm_num
    have h1 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    simpa [h0, h1] using hbound
  · have hdist := distIndepNum_le_alphaInertiaPolyOpt (completeGraph (Fin 3)) 1
    have hK3 : (completeGraph (Fin 3)).distIndepNum 1 = 1 := by
      change (⊤ : SimpleGraph (Fin 3)).distIndepNum 1 = 1
      exact distIndepNum_top le_rfl
    rwa [hK3] at hdist

/-- Exact value of $\nu_1(K_3) = 3$. -/
theorem chiInertiaPolyOpt_completeGraph_fin_three_one :
    chiInertiaPolyOpt (completeGraph (Fin 3)) 1 = ((3 : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · have hbound :=
      chiInertiaPolyOpt_le_distChromaticNum_of_isPartiallyWalkRegular
        (isPartiallyWalkRegular_completeGraph (Fin 3) 1)
    rw [distChromaticNum_completeGraph_fin_three_one] at hbound
    simpa using hbound
  · have hsum : ∑ i : Fin (Fintype.card (Fin 3)),
        Polynomial.X.eval ((completeGraph (Fin 3)).adjEigenvalues i) = 0 := by
      simpa using (completeGraph (Fin 3)).sum_adjEigenvalues_eq_zero
    have hpos : #{i : Fin (Fintype.card (Fin 3)) |
        0 < Polynomial.X.eval ((completeGraph (Fin 3)).adjEigenvalues i)} = 1 := by
      rw [card_eval_K3 (fun x ↦ 0 < x)]; norm_num
    have hneg : #{i : Fin (Fintype.card (Fin 3)) |
        Polynomial.X.eval ((completeGraph (Fin 3)).adjEigenvalues i) < 0} = 2 := by
      rw [card_eval_K3 (fun x ↦ x < 0)]; norm_num
    have hle := le_chiInertiaPolyOpt (completeGraph (Fin 3)) (k := 1) (p := Polynomial.X)
      (by simp) hsum (by rw [hpos]; norm_num)
    rw [hpos, hneg] at hle
    norm_num at hle
    exact hle

private lemma spectrumMultiset_cycleGraph_four :
    (cycleGraph 4).spectrumMultiset = ({2, 0, 0, -2} : Multiset ℝ) := by
  have hfac : ((cycleGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (-2)) := by
    rw [charpoly_adjMatrix_cycleGraph_four]
    simp only [Polynomial.C_neg, Polynomial.C_ofNat]; ring
  rw [spectrumMultiset_def, hfac, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X, Polynomial.roots_X_sub_C]
  · simp only [Multiset.insert_eq_cons, two_nsmul, Multiset.singleton_add]; abel
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 2 Polynomial.X_ne_zero)
  · exact mul_ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero 2 Polynomial.X_ne_zero))
      (Polynomial.X_sub_C_ne_zero _)

/-- The strictly decreasing list of distinct eigenvalues of $C_4$ is `[2, 0, -2]`. -/
theorem distinctEigenvaluesList_cycleGraph_four :
    distinctEigenvaluesList (cycleGraph 4) = [2, 0, -2] := by
  refine distinctEigenvaluesList_eq_of_roots (cycleGraph 4)
    spectrumMultiset_cycleGraph_four (by simp [List.pairwise_cons]) fun θ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton]
  tauto

/-- Number of distinct eigenvalues of $C_4$: `3`. -/
@[simp]
theorem numDistinctEigenvalues_cycleGraph_four :
    numDistinctEigenvalues (cycleGraph 4) = 3 := by
  rw [numDistinctEigenvalues_def, distinctEigenvaluesList_cycleGraph_four]
  rfl

/-- Exact distinct eigenvalues of $C_4$: $\theta_0 = 2$, $\theta_1 = 0$, $\theta_2 = -2$. -/
theorem distinctEig_cycleGraph_four (j : Fin (numDistinctEigenvalues (cycleGraph 4))) :
    distinctEig (cycleGraph 4) j = if j.1 = 0 then 2 else if j.1 = 1 then 0 else -2 := by
  simp only [distinctEig_def, distinctEigenvaluesList_cycleGraph_four]
  have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_cycleGraph_four] using j.2
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

/-- Exact multiplicities of the distinct eigenvalues of $C_4$: $m_0 = 1$, $m_1 = 2$, $m_2 = 1$. -/
theorem distinctEigMult_cycleGraph_four (j : Fin (numDistinctEigenvalues (cycleGraph 4))) :
    distinctEigMult (cycleGraph 4) j = if j.1 = 0 then 1 else if j.1 = 1 then 2 else 1 := by
  rw [distinctEigMult_def, eigenvalueMultiplicity_def, spectrumMultiset_cycleGraph_four,
    distinctEig_cycleGraph_four j]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]; norm_num
  · by_cases hj1 : j.1 = 1
    · simp only [hj1, ↓reduceIte, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]; norm_num
    · simp only [hj0, hj1, ↓reduceIte, Multiset.insert_eq_cons, Multiset.count_cons,
        Multiset.count_singleton]; norm_num

private lemma cycleGraph_four_witness_poly_deg :
    (Polynomial.X ^ 2 + 2 * Polynomial.X - 2 : ℝ[X]).natDegree ≤ 2 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp))

private lemma cycleGraph_four_witness_poly_diag (v : Fin 4) :
    (Polynomial.aeval ((cycleGraph 4).adjMatrix ℝ)
      (Polynomial.X ^ 2 + 2 * Polynomial.X - 2 : ℝ[X])) v v = 0 := by
  have h2 : (2 : Matrix (Fin 4) (Fin 4) ℝ) = (2 : ℝ) • 1 := by
    rw [← one_add_one_eq_two, two_smul]
  have haeval : Polynomial.aeval ((cycleGraph 4).adjMatrix ℝ)
      (Polynomial.X ^ 2 + 2 * Polynomial.X - 2 : ℝ[X]) =
      ((cycleGraph 4).adjMatrix ℝ) ^ 2 + (2 : ℝ) • (cycleGraph 4).adjMatrix ℝ - (2 : ℝ) • 1 := by
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, h2,
      smul_mul_assoc, one_mul]
  rw [haeval, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, adjMatrix_sq_apply_self, adjMatrix_apply_self, cycleGraph_degree_three_le]
  norm_num

private lemma card_eval_C4 (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card (Fin 4)) |
        P ((Polynomial.X ^ 2 + 2 * Polynomial.X - 2 : ℝ[X]).eval
          ((cycleGraph 4).adjEigenvalues i))} =
      (if P 6 then 1 else 0) + (if P (-2) then 2 else 0) + (if P (-2) then 1 else 0) := by
  let p : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X - 2
  change #{i : Fin (Fintype.card (Fin 4)) | P (p.eval ((cycleGraph 4).adjEigenvalues i))} = _
  rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig (cycleGraph 4) p P, Finset.sum_filter,
    sum_distinctEig_cast _ numDistinctEigenvalues_cycleGraph_four
      (fun x m ↦ if P (p.eval x) then m else 0), Fin.sum_univ_three]
  have hp_eval : ∀ x : ℝ, p.eval x = x ^ 2 + 2 * x - 2 := fun x ↦ by simp [p]
  simp only [distinctEig_cycleGraph_four, distinctEigMult_cycleGraph_four, finCongr_symm_apply,
    Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hp_eval]
  norm_num

/-- Exact value of $\mu_2(C_4) = 1$. -/
theorem alphaInertiaPolyOpt_cycleGraph_four_two :
    alphaInertiaPolyOpt (cycleGraph 4) 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hbound := alphaInertiaPolyOpt_le (cycleGraph 4) cycleGraph_four_witness_poly_deg
      (fun v ↦ le_of_eq (cycleGraph_four_witness_poly_diag v).symm)
    rw [card_eval_C4 (fun x ↦ 0 ≤ x)] at hbound
    have h6 : (0 : ℝ) ≤ 6 := by norm_num
    have hn2 : ¬ (0 : ℝ) ≤ -2 := by norm_num
    simpa [h6, hn2] using hbound
  · have hdist := distIndepNum_le_alphaInertiaPolyOpt (cycleGraph 4) 2
    rwa [distIndepNum_cycleGraph_four_two] at hdist

/-- Exact value of $\nu_2(C_4) = 4$. -/
theorem chiInertiaPolyOpt_cycleGraph_four_two :
    chiInertiaPolyOpt (cycleGraph 4) 2 = ((4 : ℝ) : WithBot ℝ) := by
  let p : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X - 2
  refine le_antisymm ?_ ?_
  · have hbound :=
      chiInertiaPolyOpt_le_distChromaticNum_of_isPartiallyWalkRegular
        (isPartiallyWalkRegular_cycleGraph 4 2)
    rw [distChromaticNum_cycleGraph_four_two] at hbound; simpa using hbound
  · have hsum : ∑ i : Fin (Fintype.card (Fin 4)), p.eval ((cycleGraph 4).adjEigenvalues i) = 0 := by
      rw [← (cycleGraph 4).trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues p, Matrix.trace]
      exact Finset.sum_eq_zero fun v _ ↦ cycleGraph_four_witness_poly_diag v
    have hpos : #{i : Fin (Fintype.card (Fin 4)) |
        0 < p.eval ((cycleGraph 4).adjEigenvalues i)} = 1 := by
      rw [card_eval_C4 (fun x ↦ 0 < x)]; norm_num
    have hneg : #{i : Fin (Fintype.card (Fin 4)) |
        p.eval ((cycleGraph 4).adjEigenvalues i) < 0} = 3 := by
      rw [card_eval_C4 (fun x ↦ x < 0)]; norm_num
    have hle := le_chiInertiaPolyOpt (cycleGraph 4) cycleGraph_four_witness_poly_deg hsum
      (by rw [hpos]; norm_num)
    rw [hpos, hneg] at hle; norm_num at hle; exact hle

end Witnesses

end Papers.arxiv_2605_00524

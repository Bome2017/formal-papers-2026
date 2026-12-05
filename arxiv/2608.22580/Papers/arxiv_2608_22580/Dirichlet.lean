module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Alkhozaae, Julio D. Rossi, Aelson
   Sobral, José Miguel Urbano, "The Monge--Ampère equation on graphs", arXiv:2608.22580,
   https://arxiv.org/abs/2608.22580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2608_22580.Bellman

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison Principle, Uniqueness, and Perron's Method for the Inhomogeneous Problem

This module formalizes Subsections 3.2, 3.3, and the barrier reduction and nonexistence example
of Subsection 3.4 of Alkhozaae, Rossi, Sobral, and Urbano, *The Monge--Ampère equation on
graphs* (`arXiv:2608.22580`).

## Main declarations

- `Papers.arxiv_2608_22580.eq_on_neighborFinset_of_orderStatAvg_eq`: Proposition 3.4
  (local contact propagation from $u \le v$, $u(x_0) = v(x_0)$, and $H_i[u](x_0) = H_i[v](x_0)$).
- `Papers.arxiv_2608_22580.comparison_principle_bellman`: Theorem 3.5 (comparison principle for
  subsolutions and supersolutions of `\eqref{eq:closed-form-MA}`).
- `Papers.arxiv_2608_22580.unique_bellman_dirichlet_solution` and
  `Papers.arxiv_2608_22580.unique_strictlyGraphConvex_mongeAmpere_solution`: Corollary 3.6
  (uniqueness of solutions to `\eqref{eq:M-A}`).
- `Papers.arxiv_2608_22580.subsolutionsMA` and
  `Papers.arxiv_2608_22580.perron_sup_is_unique_bellman_solution`: Theorem 3.7 (Perron's method
  for the inhomogeneous graph Monge–Ampère Dirichlet problem).
- `Papers.arxiv_2608_22580.mem_subsolutionsMA_of_extremal_sub` and
  `Papers.arxiv_2608_22580.le_extremal_super_of_mem_subsolutionsMA`: Remark 3.8 (extremal
  barriers with $H_1$ and $H_{n/2}$).
- `Papers.arxiv_2608_22580.no_extremal_subsolution_of_closed_subset` and
  `Papers.arxiv_2608_22580.no_extremal_subsolution_fin3_complete`: Example 3.9 (nonexistence
  obstruction on graphs with closed unlabeled subsets and on $K_3$).
- `Papers.arxiv_2608_22580.extremal_subsolution_of_barrier`: construction of an $H_1$-barrier
  $w_1 = -\lambda b - M$ from a barrier $b$ solving $b \ge H_{n/2}[b] + 1$.

## Source correspondence

- Subsection 3.2: Proposition `\label{prop:propagation-to-boundary}`, Theorem
  `\label{thm:comparison-principle}` (`\eqref{eq:bvp-sub}`, `\eqref{eq:bvp-super}`), and
  Corollary `\label{cor:uniqueness-solutions}`.
- Subsection 3.3: Definition of $\mathcal{S}_{\mathcal{M}}$, Theorem `\label{thm:large-sub}`,
  and Remark 3.8.
- Subsection 3.4: Example 3.9 and the barrier reduction $w_1 = -\lambda b - M$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22580

section ComparisonPrinciple

variable {V : Type*}

/-- Proposition 3.4: if $u \le v$ on $\mathcal{X}$,
$u(x_0) = v(x_0)$, and $H_i[u](x_0) = H_i[v](x_0)$ for every $i \in \{1, \dots, d\}$, then
$u = v$ on $\mathcal{N}_{x_0}$. -/
theorem eq_on_neighborFinset_of_orderStatAvg_eq (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x₀ : V) [Fintype (G.neighborSet x₀)]
    (hdeg : (G.neighborFinset x₀).card = 2 * d)
    {u v : V → ℝ} (hle : ∀ y, u y ≤ v y) (hx₀ : u x₀ = v x₀)
    (hH : ∀ i : Fin d,
      orderStatAvg G (i.1 + 1) (by omega) x₀ (by omega) u =
        orderStatAvg G (i.1 + 1) (by omega) x₀ (by omega) v) :
    ∀ y ∈ G.neighborFinset x₀, u y = v y := by
  have hlam : ∀ i : Fin d,
      discreteEigenvalue G (i.1 + 1) (by omega) x₀ (by omega) u =
        discreteEigenvalue G (i.1 + 1) (by omega) x₀ (by omega) v := by
    intro i
    simp only [discreteEigenvalue_eq_sub, hH i, hx₀]
  have hlap : graphLaplacian G u x₀ = graphLaplacian G v x₀ := by
    rw [graphLaplacian_eq_two_div_card_sum_discreteEigenvalue G hd x₀ hdeg u,
      graphLaplacian_eq_two_div_card_sum_discreteEigenvalue G hd x₀ hdeg v]
    simp only [hlam]
  rw [graphLaplacian_def, graphLaplacian_def, hx₀, sub_left_inj] at hlap
  have hcard_pos : (0 : ℝ) < ((G.neighborFinset x₀).card : ℝ) := by
    rw [hdeg]
    positivity
  have hsum_eq : ∑ y ∈ G.neighborFinset x₀, u y = ∑ y ∈ G.neighborFinset x₀, v y :=
    (div_left_inj₀ hcard_pos.ne').mp hlap
  exact (Finset.sum_eq_sum_iff_of_le fun y _ ↦ hle y).mp hsum_eq

/-- Theorem 3.5: comparison principle for subsolutions
`\eqref{eq:bvp-sub}` and supersolutions `\eqref{eq:bvp-super}` of the Bellman Dirichlet
problem. -/
theorem comparison_principle_bellman [Finite V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    {u v : V → ℝ}
    (hu_int : ∀ x (hx : x ∉ O), u x ≤ bellmanOp G d x (hdeg x hx) (f x) u)
    (hu_bdry : ∀ x (hx : x ∈ O), u x ≤ g ⟨x, hx⟩)
    (hv_int : ∀ x (hx : x ∉ O), bellmanOp G d x (hdeg x hx) (f x) v ≤ v x)
    (hv_bdry : ∀ x (hx : x ∈ O), g ⟨x, hx⟩ ≤ v x) :
    ∀ x : V, u x ≤ v x := by
  let _ := Fintype.ofFinite V
  classical
  by_contra! hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  set M : ℝ := Finset.univ.sup' huniv (fun x ↦ u x - v x)
  have hM_ge : ∀ x : V, u x - v x ≤ M := fun x ↦
    Finset.le_sup' (fun y : V ↦ u y - v y) (Finset.mem_univ x)
  have hM_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr hx₀) (hM_ge x₀)
  let A : Finset V := Finset.univ.filter (fun x ↦ u x - v x = M)
  have hA_ne : A.Nonempty := by
    obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_sup' huniv (fun x : V ↦ u x - v x)
    exact ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁.symm⟩⟩
  have hA_not_O : ∀ x ∈ A, x ∉ O := by
    intro x hxA hxO
    have hx_eq : u x - v x = M := (Finset.mem_filter.mp hxA).2
    have hle : u x ≤ v x := (hu_bdry x hxO).trans (hv_bdry x hxO)
    linarith
  let w : V → ℝ := fun y ↦ v y + M
  have huw : ∀ y : V, u y ≤ w y := fun y ↦ by dsimp [w]; linarith [hM_ge y]
  have hA_closed : ∀ x ∈ A, ∀ y ∈ G.neighborFinset x, y ∈ A := by
    intro x hxA y hy
    have hxO : x ∉ O := hA_not_O x hxA
    have hxcard : (G.neighborFinset x).card = 2 * d := hdeg x hxO
    have hx_eq : u x = w x := by
      have := (Finset.mem_filter.mp hxA).2
      dsimp [w]
      linarith
    have hchain : u x ≤ bellmanOp G d x (hdeg x hxO) (f x) u ∧
        bellmanOp G d x (hdeg x hxO) (f x) u ≤ bellmanOp G d x (hdeg x hxO) (f x) w ∧
        bellmanOp G d x (hdeg x hxO) (f x) w ≤ w x := by
      refine ⟨hu_int x hxO,
        bellmanOp_mono G hd x (hdeg x hxO) (hf x hxO).le fun z _ ↦ huw z, ?_⟩
      dsimp [w]
      rw [bellmanOp_add_const G hd x (hdeg x hxO) (hf x hxO).le v M]
      linarith [hv_int x hxO]
    have hF_eq : bellmanOp G d x (hdeg x hxO) (f x) u =
        bellmanOp G d x (hdeg x hxO) (f x) w := by
      linarith [hchain.1, hchain.2.1, hchain.2.2]
    obtain ⟨αStar, hαStar⟩ :=
      exists_weightSimplex_bellmanOp_eq G hd x (hdeg x hxO) (hf x hxO) w
    have hbdd_u := bddBelow_range_bellmanQuotient G hd x (hdeg x hxO) (hf x hxO).le u
    have hquot_le₁ : bellmanQuotient G d x (hdeg x hxO) (f x) w αStar ≤
        bellmanQuotient G d x (hdeg x hxO) (f x) u αStar := by
      rw [← hαStar, ← hF_eq]
      exact csInf_le hbdd_u ⟨αStar, rfl⟩
    have hquot_le₂ : bellmanQuotient G d x (hdeg x hxO) (f x) u αStar ≤
        bellmanQuotient G d x (hdeg x hxO) (f x) w αStar := by
      rw [bellmanQuotient_def, bellmanQuotient_def]
      refine div_le_div_of_nonneg_right ?_ (αStar.sum_pos hd).le
      refine sub_le_sub_right ?_ _
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (orderStatAvg_mono G (by omega) x (by omega) fun z _ ↦ huw z) (αStar.pos i).le
    have hquot_eq : bellmanQuotient G d x (hdeg x hxO) (f x) u αStar =
        bellmanQuotient G d x (hdeg x hxO) (f x) w αStar :=
      le_antisymm hquot_le₂ hquot_le₁
    rw [bellmanQuotient_def, bellmanQuotient_def,
      div_left_inj₀ (αStar.sum_pos hd).ne', sub_left_inj] at hquot_eq
    have hH_eq : ∀ i : Fin d,
        orderStatAvg G (i.1 + 1) (by omega) x (by omega) u =
          orderStatAvg G (i.1 + 1) (by omega) x (by omega) w := by
      have hdiff_zero : ∑ i : Fin d,
          αStar.1 i * (orderStatAvg G (i.1 + 1) (by omega) x (by omega) w -
            orderStatAvg G (i.1 + 1) (by omega) x (by omega) u) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hquot_eq, sub_self]
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ αStar.1 i * (orderStatAvg G (i.1 + 1) (by omega) x (by omega) w -
            orderStatAvg G (i.1 + 1) (by omega) x (by omega) u) := by
        intro i _
        refine mul_nonneg (αStar.pos i).le (sub_nonneg.mpr ?_)
        exact orderStatAvg_mono G (by omega) x (by omega) fun z _ ↦ huw z
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
      intro i
      have hi0 := hall i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hα0 | hsub0
      · exact absurd hα0 (αStar.pos i).ne'
      · linarith [sub_eq_zero.mp hsub0]
    have hy_eq : u y = w y :=
      eq_on_neighborFinset_of_orderStatAvg_eq G hd x (hdeg x hxO) huw hx_eq hH_eq y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    dsimp [w] at hy_eq
    linarith
  obtain ⟨xHat, hxHat_mem, hxHat_max⟩ := Finset.exists_mem_eq_sup' hA_ne u
  have hxHat_O : xHat ∉ O := hA_not_O xHat hxHat_mem
  have hxHat_card : (G.neighborFinset xHat).card = 2 * d := hdeg xHat hxHat_O
  have hdeg_ge2 : 2 ≤ (G.neighborFinset xHat).card := by omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hdeg_ge2
  have huy : u y ≤ u xHat := by
    have := Finset.le_sup' u (hA_closed xHat hxHat_mem y hy)
    linarith
  have huz : u z ≤ u xHat := by
    have := Finset.le_sup' u (hA_closed xHat hxHat_mem z hz)
    linarith
  have hH1_le : orderStatAvg G 1 le_rfl xHat (by omega) u ≤ u xHat := by
    calc
      orderStatAvg G 1 le_rfl xHat (by omega) u ≤ (u y + u z) / 2 :=
        orderStatAvg_one_le_avg G xHat (by omega) u hy hz hyz
      _ ≤ u xHat := by linarith
  have hlt : u xHat < orderStatAvg G 1 le_rfl xHat (by omega) u := by
    calc
      u xHat ≤ bellmanOp G d xHat (hdeg xHat hxHat_O) (f xHat) u := hu_int xHat hxHat_O
      _ = scalarBellmanRoot d hd (f xHat) (hf xHat hxHat_O) _ :=
        bellmanOp_eq_scalarBellmanRoot G hd xHat (hdeg xHat hxHat_O) (hf xHat hxHat_O) u
      _ < orderStatAvg G 1 le_rfl xHat (by omega) u := by
        simpa using scalarBellmanRoot_lt hd (f xHat) (hf xHat hxHat_O)
          (fun i : Fin d ↦ orderStatAvg G (i.1 + 1) (by omega) xHat (by omega) u) ⟨0, by omega⟩
  linarith

/-- Corollary 3.6, Bellman form: a solution to
`\eqref{eq:closed-form-MA}` with Dirichlet datum `g` on `O` is unique. -/
theorem unique_bellman_dirichlet_solution [Finite V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    {u v : V → ℝ}
    (hu_int : ∀ x (hx : x ∉ O), u x = bellmanOp G d x (hdeg x hx) (f x) u)
    (hu_bdry : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hv_int : ∀ x (hx : x ∉ O), v x = bellmanOp G d x (hdeg x hx) (f x) v)
    (hv_bdry : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    u = v := by
  ext x
  apply le_antisymm
  · exact comparison_principle_bellman G O hd hdeg f hf g
      (fun y hy ↦ (hu_int y hy).le) (fun y hy ↦ (hu_bdry y hy).le)
      (fun y hy ↦ (hv_int y hy).ge) (fun y hy ↦ (hv_bdry y hy).ge) x
  · exact comparison_principle_bellman G O hd hdeg f hf g
      (fun y hy ↦ (hv_int y hy).le) (fun y hy ↦ (hv_bdry y hy).le)
      (fun y hy ↦ (hu_int y hy).ge) (fun y hy ↦ (hu_bdry y hy).ge) x

/-- Corollary 3.6, Monge–Ampère form: a strictly
graph-convex solution to $\mathcal{M}[u] = f$ on $\mathcal{X} \setminus \mathcal{O}$ with
$u = g$ on $\mathcal{O}$ is unique. -/
theorem unique_strictlyGraphConvex_mongeAmpere_solution [Finite V]
    (G : SimpleGraph V) [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    {u v : V → ℝ}
    (hu_conv : IsStrictlyGraphConvexOn G Oᶜ u)
    (hu_ma : ∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) u = f x)
    (hu_bdry : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hv_conv : IsStrictlyGraphConvexOn G Oᶜ v)
    (hv_ma : ∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) v = f x)
    (hv_bdry : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    u = v := by
  classical
  have hu_bell := (bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq
    G O hd hdeg f hf u).mpr ⟨hu_conv, hu_ma⟩
  have hv_bell := (bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq
    G O hd hdeg f hf v).mpr ⟨hv_conv, hv_ma⟩
  exact unique_bellman_dirichlet_solution G O hd hdeg f hf g hu_bell hu_bdry hv_bell hv_bdry

end ComparisonPrinciple

section PerronMethod

variable {V : Type*}

/-- The class $\mathcal{S}_{\mathcal{M}}$ of subsolutions to the inhomogeneous graph
Monge–Ampère Dirichlet problem:
$$v(x) \le F[v](x) \quad (x \in \mathcal{X} \setminus \mathcal{O}), \qquad
v(x) \le g(x) \quad (x \in \mathcal{O}).$$ -/
def subsolutionsMA (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (g : O → ℝ) : Set (V → ℝ) :=
  {v : V → ℝ |
    (∀ x (hx : x ∉ O), v x ≤ bellmanOp G d x (hdeg x hx) (f x) v) ∧
    (∀ x (hx : x ∈ O), v x ≤ g ⟨x, hx⟩)}

/-- Pointwise Perron envelope $u(x) = \sup_{v \in \mathcal{S}} v(x)$ of a family of functions
`S : Set (V → ℝ)`. -/
noncomputable def perronSup (S : Set (V → ℝ)) (x : V) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ S, v x = r}

/-- Boundary modification $u^g$ setting $u^g(x) = g(x)$ on $x \in \mathcal{O}$ and $u^g(x) = u(x)$
on $x \notin \mathcal{O}$. -/
noncomputable def boundaryUpdate (O : Set V) (g : O → ℝ) (u : V → ℝ) (x : V) : ℝ := by
  classical
  exact if hx : x ∈ O then g ⟨x, hx⟩ else u x

@[simp]
theorem boundaryUpdate_of_mem {O : Set V} (g : O → ℝ) (u : V → ℝ) {x : V} (hx : x ∈ O) :
    boundaryUpdate O g u x = g ⟨x, hx⟩ := by
  unfold boundaryUpdate
  simp only [hx, ↓reduceDIte]

@[simp]
theorem boundaryUpdate_of_notMem {O : Set V} (g : O → ℝ) (u : V → ℝ) {x : V} (hx : x ∉ O) :
    boundaryUpdate O g u x = u x := by
  unfold boundaryUpdate
  simp only [hx, ↓reduceDIte]

/-- Single-vertex upward perturbation $\tilde{u}$ increasing $u(\tilde{x})$ by $\delta$. -/
noncomputable def bumpAt [DecidableEq V] (u : V → ℝ) (xTilde : V) (δ : ℝ) (x : V) : ℝ :=
  if x = xTilde then u xTilde + δ else u x

@[simp]
theorem bumpAt_self [DecidableEq V] (u : V → ℝ) (xTilde : V) (δ : ℝ) :
    bumpAt u xTilde δ xTilde = u xTilde + δ := by
  simp [bumpAt]

@[simp]
theorem bumpAt_of_ne [DecidableEq V] (u : V → ℝ) {xTilde x : V} (δ : ℝ) (h : x ≠ xTilde) :
    bumpAt u xTilde δ x = u x := by
  simp [bumpAt, h]

theorem bumpAt_ge [DecidableEq V] (u : V → ℝ) (xTilde : V) {δ : ℝ} (hδ : 0 ≤ δ) (x : V) :
    u x ≤ bumpAt u xTilde δ x := by
  by_cases h : x = xTilde
  · subst h; simp [hδ]
  · simp [h]

/-- Theorem 3.7: if $\mathcal{S}_{\mathcal{M}}$ is nonempty and
pointwise bounded from above, then $u(x) = \sup_{v \in \mathcal{S}_{\mathcal{M}}} v(x)$ is the
unique solution to the Bellman Dirichlet problem `\eqref{eq:closed-form-MA}` (and hence the
unique strictly graph-convex solution to `\eqref{eq:M-A}`). -/
theorem perron_sup_is_unique_bellman_solution [Finite V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ)
    (hne : (subsolutionsMA G O hdeg f g).Nonempty)
    (hbdd : ∀ x : V, ∃ M : ℝ, ∀ v ∈ subsolutionsMA G O hdeg f g, v x ≤ M) :
    let u := perronSup (subsolutionsMA G O hdeg f g)
    (∀ x (hx : x ∉ O), u x = bellmanOp G d x (hdeg x hx) (f x) u) ∧
    (∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩) ∧
    (∀ w : V → ℝ,
      (∀ x (hx : x ∉ O), w x = bellmanOp G d x (hdeg x hx) (f x) w) →
      (∀ x (hx : x ∈ O), w x = g ⟨x, hx⟩) → w = u) := by
  classical
  intro u
  set S := subsolutionsMA G O hdeg f g
  have hval_ne : ∀ x : V, {r : ℝ | ∃ v ∈ S, v x = r}.Nonempty := by
    intro x
    obtain ⟨v₀, hv₀⟩ := hne
    exact ⟨v₀ x, v₀, hv₀, rfl⟩
  have hval_bdd : ∀ x : V, BddAbove {r : ℝ | ∃ v ∈ S, v x = r} := by
    intro x
    obtain ⟨M, hM⟩ := hbdd x
    refine ⟨M, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact hM v hv
  have hle_u : ∀ v ∈ S, ∀ x : V, v x ≤ u x := fun v hv x ↦
    le_csSup (hval_bdd x) ⟨v, hv, rfl⟩
  have hu_mem : u ∈ S := by
    refine ⟨?_, ?_⟩
    · intro x hx
      refine csSup_le (hval_ne x) ?_
      rintro r ⟨v, hv, rfl⟩
      calc
        v x ≤ bellmanOp G d x (hdeg x hx) (f x) v := hv.1 x hx
        _ ≤ bellmanOp G d x (hdeg x hx) (f x) u :=
          bellmanOp_mono G hd x (hdeg x hx) (hf x hx).le fun y _ ↦ hle_u v hv y
    · intro x hx
      refine csSup_le (hval_ne x) ?_
      rintro r ⟨v, hv, rfl⟩
      exact hv.2 x hx
  have hu_bdry : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩ := by
    intro x hx
    let ug : V → ℝ := boundaryUpdate O g u
    have hu_le_ug : ∀ y : V, u y ≤ ug y := by
      intro y
      by_cases hyO : y ∈ O
      · simp only [ug, boundaryUpdate_of_mem g u hyO]
        exact hu_mem.2 y hyO
      · simp [ug, hyO]
    have hug_mem : ug ∈ S := by
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [ug, boundaryUpdate_of_notMem g u hy]
        calc
          u y ≤ bellmanOp G d y (hdeg y hy) (f y) u := hu_mem.1 y hy
          _ ≤ bellmanOp G d y (hdeg y hy) (f y) ug :=
            bellmanOp_mono G hd y (hdeg y hy) (hf y hy).le fun z _ ↦ hu_le_ug z
      · intro y hy
        simp [ug, hy]
    have hug_le_u : ug x ≤ u x := hle_u ug hug_mem x
    have hu_le_g : u x ≤ ug x := hu_le_ug x
    have : u x = ug x := le_antisymm hu_le_g hug_le_u
    simpa [ug, hx] using this
  have hu_int : ∀ x (hx : x ∉ O), u x = bellmanOp G d x (hdeg x hx) (f x) u := by
    intro xTilde hxTilde
    apply le_antisymm (hu_mem.1 xTilde hxTilde)
    by_contra! hlt
    set δ : ℝ := bellmanOp G d xTilde (hdeg xTilde hxTilde) (f xTilde) u - u xTilde
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let uTilde : V → ℝ := bumpAt u xTilde δ
    have hu_le_uTilde : ∀ y : V, u y ≤ uTilde y := bumpAt_ge u xTilde hδ_pos.le
    have huTilde_mem : uTilde ∈ S := by
      refine ⟨?_, ?_⟩
      · intro y hy
        by_cases hyx : y = xTilde
        · subst hyx
          simp only [uTilde, bumpAt_self]
          calc
            u y + δ = bellmanOp G d y (hdeg y hy) (f y) u := by dsimp [δ]; ring
            _ ≤ bellmanOp G d y (hdeg y hy) (f y) uTilde :=
              bellmanOp_mono G hd y (hdeg y hy) (hf y hy).le fun z _ ↦ hu_le_uTilde z
        · simp only [uTilde, bumpAt_of_ne u δ hyx]
          calc
            u y ≤ bellmanOp G d y (hdeg y hy) (f y) u := hu_mem.1 y hy
            _ ≤ bellmanOp G d y (hdeg y hy) (f y) uTilde :=
              bellmanOp_mono G hd y (hdeg y hy) (hf y hy).le fun z _ ↦ hu_le_uTilde z
      · intro y hy
        have hyx : y ≠ xTilde := fun h ↦ hxTilde (h ▸ hy)
        simp only [uTilde, bumpAt_of_ne u δ hyx]
        exact hu_mem.2 y hy
    have hle_sup := hle_u uTilde huTilde_mem xTilde
    simp only [uTilde, bumpAt_self] at hle_sup
    linarith
  refine ⟨hu_int, hu_bdry, ?_⟩
  intro w hw_int hw_bdry
  exact unique_bellman_dirichlet_solution G O hd hdeg f hf g hw_int hw_bdry hu_int hu_bdry

/-- Remark 3.8 (lower barrier): any function $w_1$ satisfying
$w_1(x) \le H_1[w_1](x) - f(x)^{1/d}$ on $\mathcal{X} \setminus \mathcal{O}$ and
$w_1 \le g$ on $\mathcal{O}$ belongs to $\mathcal{S}_{\mathcal{M}}$. -/
theorem mem_subsolutionsMA_of_extremal_sub (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 ≤ f x) (g : O → ℝ) {w₁ : V → ℝ}
    (hw₁_int : ∀ x (hx : x ∉ O),
      w₁ x ≤ orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) w₁ -
        f x ^ ((1 : ℝ) / d))
    (hw₁_bdry : ∀ x (hx : x ∈ O), w₁ x ≤ g ⟨x, hx⟩) :
    w₁ ∈ subsolutionsMA G O hdeg f g := by
  refine ⟨fun x hx ↦ ?_, hw₁_bdry⟩
  exact (hw₁_int x hx).trans
    (bellmanOp_ge_orderStatAvg_one_sub G hd x (hdeg x hx) (hf x hx) w₁)

/-- Remark 3.8 (upper barrier): if $w_d$ satisfies $H_d[w_d](x) \le w_d(x)$ on
$\mathcal{X} \setminus \mathcal{O}$ and $g \le w_d$ on $\mathcal{O}$, then every subsolution
$w \in \mathcal{S}_{\mathcal{M}}$ satisfies $w \le w_d$ on $\mathcal{X}$. -/
theorem le_extremal_super_of_mem_subsolutionsMA [Finite V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ) {wd : V → ℝ}
    (hwd_int : ∀ x (hx : x ∉ O),
      orderStatAvg G d hd x (hdeg x hx).ge wd ≤ wd x)
    (hwd_bdry : ∀ x (hx : x ∈ O), g ⟨x, hx⟩ ≤ wd x)
    {w : V → ℝ} (hw : w ∈ subsolutionsMA G O hdeg f g) :
    ∀ x : V, w x ≤ wd x :=
  comparison_principle_bellman G O hd hdeg f hf g hw.1 hw.2
    (fun x hx ↦ (bellmanOp_le_orderStatAvg_top G hd x (hdeg x hx) (hf x hx).le wd).trans
      (hwd_int x hx))
    hwd_bdry

/-- Constant upper bound on $\mathcal{S}_{\mathcal{M}}$ from any upper bound $C$ on $g$:
if $g \le C$ on $\mathcal{O}$, then $w \le C$ on $\mathcal{X}$ for all
$w \in \mathcal{S}_{\mathcal{M}}$. -/
theorem le_const_of_mem_subsolutionsMA [Finite V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (g : O → ℝ) {C : ℝ}
    (hC : ∀ x (hx : x ∈ O), g ⟨x, hx⟩ ≤ C)
    {w : V → ℝ} (hw : w ∈ subsolutionsMA G O hdeg f g) :
    ∀ x : V, w x ≤ C := by
  refine le_extremal_super_of_mem_subsolutionsMA G O hd hdeg f hf g (wd := fun _ ↦ C) ?_ hC hw
  intro x hx
  have hxcard := hdeg x hx
  have h0 : orderStatAvg G d hd x hxcard.ge (fun _ ↦ 0) = 0 := by
    apply le_antisymm
    · obtain ⟨y, hy, z, hz, hyz⟩ :=
        Finset.one_lt_card.mp (by omega : 2 ≤ (G.neighborFinset x).card)
      calc
        orderStatAvg G d hd x hxcard.ge (fun _ ↦ 0)
            ≤ pairAvgMax (fun _ ↦ 0) (G.neighborFinset x) (by omega) :=
          orderStatAvg_le_pairAvgMax G hd x hxcard.ge (fun _ ↦ 0) (Finset.Subset.refl _) hxcard
        _ ≤ 0 := pairAvgMax_le (by omega) fun _ _ _ _ _ ↦ by norm_num
    · refine le_orderStatAvg G hd x hxcard.ge (fun _ ↦ 0) fun S _ hCard ↦ ?_
      obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ S.card)
      calc
        (0 : ℝ) = ((0 : ℝ) + 0) / 2 := by norm_num
        _ ≤ pairAvgMax (fun _ ↦ 0) S (by omega) :=
          le_pairAvgMax (u := fun _ ↦ 0) (by omega) hy hz hyz
  have hshift := orderStatAvg_add_const G hd x hxcard.ge (fun _ ↦ (0 : ℝ)) C
  simpa [h0] using hshift.le

/-- Example 3.9 (general closed-subset obstruction): if there exists a nonempty finite subset
$A \subseteq \mathcal{X} \setminus \mathcal{O}$ such that $\mathcal{N}_x \subseteq A$ for every
$x \in A$, $|\mathcal{N}_x| \ge 2$, and $f(x) > 0$, then no $H_1$-subsolution $w_1$ exists. -/
theorem no_extremal_subsolution_of_closed_subset (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x)
    {A : Finset V} (hAne : A.Nonempty) (hAO : ∀ x ∈ A, x ∉ O)
    (hAclosed : ∀ x ∈ A, G.neighborFinset x ⊆ A) :
    ¬ ∃ w₁ : V → ℝ, ∀ x (hx : x ∉ O),
      w₁ x ≤ orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) w₁ -
        f x ^ ((1 : ℝ) / d) := by
  rintro ⟨w₁, hw₁⟩
  obtain ⟨xHat, hxHat_mem, hxHat_max⟩ := Finset.exists_mem_eq_sup' hAne w₁
  have hxHat_O : xHat ∉ O := hAO xHat hxHat_mem
  have hdeg_ge2 : 2 ≤ (G.neighborFinset xHat).card := by
    have := hdeg xHat hxHat_O; omega
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hdeg_ge2
  have hwy : w₁ y ≤ w₁ xHat := by
    have := Finset.le_sup' w₁ (hAclosed xHat hxHat_mem hy)
    linarith
  have hwz : w₁ z ≤ w₁ xHat := by
    have := Finset.le_sup' w₁ (hAclosed xHat hxHat_mem hz)
    linarith
  have hH1_le : orderStatAvg G 1 le_rfl xHat (by omega) w₁ ≤ w₁ xHat := by
    calc
      orderStatAvg G 1 le_rfl xHat (by omega) w₁ ≤ (w₁ y + w₁ z) / 2 :=
        orderStatAvg_one_le_avg G xHat (by omega) w₁ hy hz hyz
      _ ≤ w₁ xHat := by linarith
  have hfr_pos : 0 < f xHat ^ ((1 : ℝ) / d) := Real.rpow_pos_of_pos (hf xHat hxHat_O) _
  linarith [hw₁ xHat hxHat_O]

/-- Example 3.9 (explicit $K_3$ counterexample): on the complete graph on `Fin 3` with
$\mathcal{O} = \emptyset$ and $f \equiv 1$, no $H_1$-subsolution $w_1$ exists. -/
theorem no_extremal_subsolution_fin3_complete :
    let G : SimpleGraph (Fin 3) := ⊤
    have hdeg : ∀ x ∉ (∅ : Set (Fin 3)), (G.neighborFinset x).card = 2 * 1 := by
      intro x _
      fin_cases x <;> decide
    ¬ ∃ w₁ : Fin 3 → ℝ, ∀ x (hx : x ∉ (∅ : Set (Fin 3))),
      w₁ x ≤ orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) w₁ -
        (1 : ℝ) ^ ((1 : ℝ) / (1 : ℕ)) := by
  intro G hdeg
  exact no_extremal_subsolution_of_closed_subset G ∅ le_rfl hdeg (fun _ ↦ 1)
    (fun _ _ ↦ zero_lt_one) (A := Finset.univ) Finset.univ_nonempty
    (fun _ _ ↦ Set.notMem_empty _) (fun _ _ ↦ Finset.subset_univ _)

/-- Negation-scaling identity for order-statistic averages (`\eqref{eq:system}` bridge):
for $\lambda \ge 0$ and $2d$ neighbors ($d \ge 1$),
$H_1[-\lambda b - M](x) = -\lambda H_d[b](x) - M$. -/
theorem orderStatAvg_one_neg_mul_sub (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {lam : ℝ} (hlam : 0 ≤ lam) (M : ℝ) (b : V → ℝ) :
    orderStatAvg G 1 le_rfl x (by omega) (fun y ↦ -lam * b y - M) =
      -lam * orderStatAvg G d hd x hdeg.ge b - M := by
  rw [orderStatAvg_top_eq_pairAvgMax G hd x hdeg b]
  have h2 : 2 ≤ (G.neighborFinset x).card := by omega
  apply le_antisymm
  · obtain ⟨y, hy, z, hz, hyz, hmax⟩ := exists_pair_pairAvgMax_eq (u := b) h2
    calc
      orderStatAvg G 1 le_rfl x (by omega) (fun w ↦ -lam * b w - M)
          ≤ ((-lam * b y - M) + (-lam * b z - M)) / 2 :=
        orderStatAvg_one_le_avg G x (by omega) _ hy hz hyz
      _ = -lam * ((b y + b z) / 2) - M := by ring
      _ = -lam * pairAvgMax b (G.neighborFinset x) h2 - M := by rw [hmax]
  · refine le_orderStatAvg G le_rfl x (by omega) _ fun S hSub hCard ↦ ?_
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ S.card)
    have hle_max : (b y + b z) / 2 ≤ pairAvgMax b (G.neighborFinset x) h2 :=
      le_pairAvgMax h2 (hSub hy) (hSub hz) hyz
    have h1 : -lam * pairAvgMax b (G.neighborFinset x) h2 - M ≤
        ((-lam * b y - M) + (-lam * b z - M)) / 2 := by
      have : -lam * pairAvgMax b (G.neighborFinset x) h2 ≤ -lam * ((b y + b z) / 2) :=
        mul_le_mul_of_nonpos_left hle_max (neg_nonpos.mpr hlam)
      linarith
    exact h1.trans (le_pairAvgMax (u := fun w ↦ -lam * b w - M) (by omega) hy hz hyz)

/-- Barrier reduction (Subsection 3.4): if $b : \mathcal{X} \to \mathbb{R}$ satisfies
$b(x) \ge H_d[b](x) + 1$ on $\mathcal{X} \setminus \mathcal{O}$ and $b \ge 0$ on $\mathcal{O}$,
then $w_1(x) \coloneqq -\lambda b(x) - M$ (with
$\lambda \ge \sup_{\mathcal{X} \setminus \mathcal{O}} f^{1/d}$ and
$M \ge \sup_{\mathcal{O}} |g|$) satisfies $w_1(x) \le H_1[w_1](x) - f(x)^{1/d}$
on $\mathcal{X} \setminus \mathcal{O}$ and $w_1 \le g$ on $\mathcal{O}$. -/
theorem extremal_subsolution_of_barrier (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (g : O → ℝ) {b : V → ℝ}
    (hb_int : ∀ x (hx : x ∉ O),
      orderStatAvg G d hd x (hdeg x hx).ge b + 1 ≤ b x)
    (hb_bdry : ∀ x ∈ O, 0 ≤ b x)
    {lam M : ℝ} (hlam_nonneg : 0 ≤ lam)
    (hlam : ∀ x ∉ O, f x ^ ((1 : ℝ) / d) ≤ lam)
    (hM : ∀ x (hx : x ∈ O), |g ⟨x, hx⟩| ≤ M) :
    let w₁ : V → ℝ := fun x ↦ -lam * b x - M
    (∀ x (hx : x ∉ O),
      w₁ x ≤ orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) w₁ -
        f x ^ ((1 : ℝ) / d)) ∧
    (∀ x (hx : x ∈ O), w₁ x ≤ g ⟨x, hx⟩) := by
  intro w₁
  refine ⟨?_, ?_⟩
  · intro x hx
    dsimp [w₁]
    rw [orderStatAvg_one_neg_mul_sub G hd x (hdeg x hx) hlam_nonneg M b]
    have h1 : -lam * b x ≤ -lam * (orderStatAvg G d hd x (hdeg x hx).ge b + 1) :=
      mul_le_mul_of_nonpos_left (hb_int x hx) (neg_nonpos.mpr hlam_nonneg)
    have h2 := hlam x hx
    linarith
  · intro x hx
    dsimp [w₁]
    have h1 : -M ≤ g ⟨x, hx⟩ := by linarith [neg_abs_le (g ⟨x, hx⟩), hM x hx]
    have h2 : 0 ≤ lam * b x := mul_nonneg hlam_nonneg (hb_bdry x hx)
    linarith

end PerronMethod

end Papers.arxiv_2608_22580

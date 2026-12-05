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

public import Papers.arxiv_2608_22580.Dirichlet

import Mathlib.Tactic.Linarith

/-!
# The Homogeneous Graph Monge–Ampère Equation

This module formalizes Section 5 of Alkhozaae, Rossi, Sobral, and Urbano, *The Monge--Ampère
equation on graphs* (`arXiv:2608.22580`).

## Main declarations

- `Papers.arxiv_2608_22580.isGraphConvexOn_and_graphMongeAmpere_eq_zero_iff`: equivalence
  between graph convexity with $\mathcal{M}[u](x) = 0$ and the minimal-eigenvalue equation
  $u(x) = H_1[u](x)$ (`\eqref{eq:H-M-A}`).
- `Papers.arxiv_2608_22580.PluckingCondition`: the reachability / 1-degeneracy condition
  `\eqref{eq:plucking-condition}` / `\eqref{eq:H1-reachability}` on
  $\mathcal{X} \setminus \mathcal{O}$.
- `Papers.arxiv_2608_22580.exists_two_eq_of_orderStatAvg_one_eq`: Lemma 5.1 (two-neighbor
  contact propagation for $H_1$).
- `Papers.arxiv_2608_22580.homo_comparison_principle`: Theorem 5.2 (comparison principle for
  subsolutions and supersolutions of `\eqref{eq:H-M-A}`).
- `Papers.arxiv_2608_22580.homo_uniqueness`: Corollary 5.3 (uniqueness for `\eqref{eq:H-M-A}`).
- `Papers.arxiv_2608_22580.subsolutionsHom` and
  `Papers.arxiv_2608_22580.homo_perron_existence_uniqueness`: Theorem 5.4 (existence and
  uniqueness for `\eqref{eq:H-M-A}` via Perron's method).

## Source correspondence

- Section 5 introduction: Reduction of $\mathcal{M}[u](x) = 0$ for graph-convex functions to
  `\eqref{eq:H-M-A}` and reachability condition `\eqref{eq:H1-reachability}`.
- Subsection 5.1: Lemma `\label{lem:H1-contact-propagation}`, Theorem
  `\label{thm:homo-comparison-principle}`, and Corollary `\label{cor:homo-uniqueness}`.
- Subsection 5.2: Definition of $\mathcal{S}_H$ and Theorem `\label{thm:homo-perron}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22580

section HomogeneousReduction

variable {V : Type*}

/-- Reachability / 1-degeneracy condition (`\eqref{eq:plucking-condition}` and
`\eqref{eq:H1-reachability}`): every nonempty finite subset $S \subseteq \mathcal{X} \setminus
\mathcal{O}$ contains a vertex $x \in S$ with $|\mathcal{N}_x \cap S| \le 1$. -/
def PluckingCondition [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V) : Prop :=
  ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, x ∉ O) →
    ∃ x ∈ S, (G.neighborFinset x ∩ S).card ≤ 1

/-- Reduction of the homogeneous graph Monge–Ampère equation (`\eqref{eq:H-M-A}`):
a function $u : \mathcal{X} \to \mathbb{R}$ is graph-convex on $\mathcal{X} \setminus \mathcal{O}$
and satisfies $\mathcal{M}[u](x) = 0$ on $\mathcal{X} \setminus \mathcal{O}$ if and only if
$u(x) = H_1[u](x)$ for every $x \in \mathcal{X} \setminus \mathcal{O}$. -/
theorem isGraphConvexOn_and_graphMongeAmpere_eq_zero_iff (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (u : V → ℝ) :
    (IsGraphConvexOn G Oᶜ u ∧
      ∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) u = 0) ↔
    (∀ x (hx : x ∉ O), u x = orderStatAvg G 1 le_rfl x (by have := hdeg x hx; omega) u) := by
  have h2 : ∀ x ∈ Oᶜ, 2 ≤ (G.neighborFinset x).card := fun x hx ↦ by
    have := hdeg x hx; omega
  constructor
  · rintro ⟨hconv, hma⟩ x hx
    have hprod := hma x hx
    rw [graphMongeAmpere_def, Finset.prod_eq_zero_iff] at hprod
    obtain ⟨i, _, hi0⟩ := hprod
    have hnonneg :=
      (isGraphConvexOn_iff_discreteEigenvalue_one_nonneg G Oᶜ h2 u).mp hconv x hx
    have hmono := discreteEigenvalue_mono_index G (k₁ := 1) (k₂ := i.1 + 1) le_rfl
      (by omega) x (by have := hdeg x hx; omega) u
    have hlam1_zero : discreteEigenvalue G 1 le_rfl x (h2 x hx) u = 0 := by
      linarith
    rw [discreteEigenvalue_eq_sub] at hlam1_zero
    linarith
  · intro hfixed
    have hconv : IsGraphConvexOn G Oᶜ u := by
      refine (isGraphConvexOn_iff_discreteEigenvalue_one_nonneg G Oᶜ h2 u).mpr fun x hx ↦ ?_
      rw [discreteEigenvalue_eq_sub, ← hfixed x hx, sub_self]
    refine ⟨hconv, fun x hx ↦ ?_⟩
    rw [graphMongeAmpere_def]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) ?_
    rw [discreteEigenvalue_eq_sub, ← hfixed x hx, sub_self]

end HomogeneousReduction

section HomogeneousComparison

variable {V : Type*}

/-- Lemma 5.1: if $p \le q$ on $\mathcal{X}$ and
$H_1[p](x) = H_1[q](x)$ at a vertex $x$ with $|\mathcal{N}_x| \ge 2$, then there exist two
distinct neighbors $y, z \in \mathcal{N}_x$ with $p(y) = q(y)$ and $p(z) = q(z)$. -/
theorem exists_two_eq_of_orderStatAvg_one_eq (G : SimpleGraph V)
    (x : V) [Fintype (G.neighborSet x)] (hdeg : 2 ≤ (G.neighborFinset x).card)
    {p q : V → ℝ} (hle : ∀ y, p y ≤ q y)
    (hH1 : orderStatAvg G 1 le_rfl x hdeg p = orderStatAvg G 1 le_rfl x hdeg q) :
    ∃ y ∈ G.neighborFinset x, ∃ z ∈ G.neighborFinset x, y ≠ z ∧ p y = q y ∧ p z = q z := by
  obtain ⟨y, hy, z, hz, hyz, hq_eq⟩ := exists_pair_orderStatAvg_one_eq G x hdeg q
  have hp_le : orderStatAvg G 1 le_rfl x hdeg p ≤ (p y + p z) / 2 :=
    orderStatAvg_one_le_avg G x hdeg p hy hz hyz
  have hpy := hle y
  have hpz := hle z
  refine ⟨y, hy, z, hz, hyz, ?_, ?_⟩ <;> linarith

/-- Theorem 5.2: under the reachability condition
`\eqref{eq:H1-reachability}`, if $u \le H_1[u]$ and $v \ge H_1[v]$ on $\mathcal{X} \setminus
\mathcal{O}$ with $u \le g \le v$ on $\mathcal{O}$, then $u \le v$ on $\mathcal{X}$. -/
theorem homo_comparison_principle [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hreach : PluckingCondition G O)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    {u v : V → ℝ}
    (hu_int : ∀ x (hx : x ∉ O), u x ≤ orderStatAvg G 1 le_rfl x (hdeg2 x hx) u)
    (hu_bdry : ∀ x (hx : x ∈ O), u x ≤ g ⟨x, hx⟩)
    (hv_int : ∀ x (hx : x ∉ O), orderStatAvg G 1 le_rfl x (hdeg2 x hx) v ≤ v x)
    (hv_bdry : ∀ x (hx : x ∈ O), g ⟨x, hx⟩ ≤ v x) :
    ∀ x : V, u x ≤ v x := by
  let _ := Fintype.ofFinite V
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
  obtain ⟨xHat, hxHat_mem, hcard_le⟩ := hreach A hA_ne hA_not_O
  have hxHat_O : xHat ∉ O := hA_not_O xHat hxHat_mem
  have hxHat_eq : u xHat = w xHat := by
    have := (Finset.mem_filter.mp hxHat_mem).2
    dsimp [w]
    linarith
  have hchain₁ : u xHat ≤ orderStatAvg G 1 le_rfl xHat (hdeg2 xHat hxHat_O) u :=
    hu_int xHat hxHat_O
  have hchain₂ : orderStatAvg G 1 le_rfl xHat (hdeg2 xHat hxHat_O) u ≤
      orderStatAvg G 1 le_rfl xHat (hdeg2 xHat hxHat_O) w :=
    orderStatAvg_mono G le_rfl xHat (hdeg2 xHat hxHat_O) fun y _ ↦ huw y
  have hchain₃ : orderStatAvg G 1 le_rfl xHat (hdeg2 xHat hxHat_O) w ≤ w xHat := by
    dsimp [w]
    rw [orderStatAvg_add_const]
    linarith [hv_int xHat hxHat_O]
  have hH1_eq : orderStatAvg G 1 le_rfl xHat (hdeg2 xHat hxHat_O) u =
      orderStatAvg G 1 le_rfl xHat (hdeg2 xHat hxHat_O) w := by
    linarith
  obtain ⟨y, hy, z, hz, hyz, hy_eq, hz_eq⟩ :=
    exists_two_eq_of_orderStatAvg_one_eq G xHat (hdeg2 xHat hxHat_O) huw hH1_eq
  have hyA : y ∈ G.neighborFinset xHat ∩ A := by
    refine Finset.mem_inter.mpr ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩⟩
    dsimp [w] at hy_eq
    linarith
  have hzA : z ∈ G.neighborFinset xHat ∩ A := by
    refine Finset.mem_inter.mpr ⟨hz, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩
    dsimp [w] at hz_eq
    linarith
  have hcard_ge : 2 ≤ (G.neighborFinset xHat ∩ A).card :=
    Finset.one_lt_card.mpr ⟨y, hyA, z, hzA, hyz⟩
  omega

/-- Corollary 5.3: under `\eqref{eq:H1-reachability}`, a
solution to the homogeneous Dirichlet problem `\eqref{eq:H-M-A}` is unique. -/
theorem homo_uniqueness [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hreach : PluckingCondition G O)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ)
    {u v : V → ℝ}
    (hu_int : ∀ x (hx : x ∉ O), u x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) u)
    (hu_bdry : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩)
    (hv_int : ∀ x (hx : x ∉ O), v x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) v)
    (hv_bdry : ∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩) :
    u = v := by
  ext x
  apply le_antisymm
  · exact homo_comparison_principle G O hreach hdeg2 g
      (fun y hy ↦ (hu_int y hy).le) (fun y hy ↦ (hu_bdry y hy).le)
      (fun y hy ↦ (hv_int y hy).ge) (fun y hy ↦ (hv_bdry y hy).ge) x
  · exact homo_comparison_principle G O hreach hdeg2 g
      (fun y hy ↦ (hv_int y hy).le) (fun y hy ↦ (hv_bdry y hy).le)
      (fun y hy ↦ (hu_int y hy).ge) (fun y hy ↦ (hu_bdry y hy).ge) x

end HomogeneousComparison

section HomogeneousPerron

variable {V : Type*}

/-- The class $\mathcal{S}_H$ of subsolutions to the homogeneous problem `\eqref{eq:H-M-A}`:
$$v(x) \le H_1[v](x) \quad (x \in \mathcal{X} \setminus \mathcal{O}), \qquad
v(x) = g(x) \quad (x \in \mathcal{O}).$$ -/
def subsolutionsHom (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ) : Set (V → ℝ) :=
  {v : V → ℝ |
    (∀ x (hx : x ∉ O), v x ≤ orderStatAvg G 1 le_rfl x (hdeg2 x hx) v) ∧
    (∀ x (hx : x ∈ O), v x = g ⟨x, hx⟩)}

/-- Helper lemma: `H_1` evaluated on a constant function `fun _ ↦ C` equals `C`. -/
theorem orderStatAvg_one_const (G : SimpleGraph V) (x : V)
    [Fintype (G.neighborSet x)] (hdeg : 2 ≤ (G.neighborFinset x).card) (C : ℝ) :
    orderStatAvg G 1 le_rfl x hdeg (fun _ ↦ C) = C := by
  have h0 : orderStatAvg G 1 le_rfl x hdeg (fun _ ↦ 0) = 0 := by
    apply le_antisymm
    · obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hdeg
      calc
        orderStatAvg G 1 le_rfl x hdeg (fun _ ↦ 0) ≤ ((0 : ℝ) + 0) / 2 :=
          orderStatAvg_one_le_avg G x hdeg (fun _ ↦ 0) hy hz hyz
        _ = 0 := by norm_num
    · refine le_orderStatAvg G le_rfl x hdeg (fun _ ↦ 0) fun S _ hCard ↦ ?_
      obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 2 ≤ S.card)
      calc
        (0 : ℝ) = ((0 : ℝ) + 0) / 2 := by norm_num
        _ ≤ pairAvgMax (fun _ ↦ 0) S (by omega) :=
          le_pairAvgMax (u := fun _ ↦ 0) (by omega) hy hz hyz
  have hshift := orderStatAvg_add_const G le_rfl x hdeg (fun _ ↦ (0 : ℝ)) C
  simpa [h0] using hshift

/-- When $\mathcal{O} \ne \emptyset$ and `\eqref{eq:H1-reachability}` holds, the class
$\mathcal{S}_H$ is nonempty and uniformly bounded from above. -/
theorem subsolutionsHom_nonempty_and_bddAbove [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hreach : PluckingCondition G O)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ) (hO : O.Nonempty) :
    (subsolutionsHom G O hdeg2 g).Nonempty ∧
    ∃ C : ℝ, ∀ v ∈ subsolutionsHom G O hdeg2 g, ∀ x : V, v x ≤ C := by
  let _ := Fintype.ofFinite V
  classical
  let OFin : Finset V := Finset.univ.filter (· ∈ O)
  have hOFin : OFin.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hO
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  let gExt : V → ℝ := fun x ↦ if hx : x ∈ O then g ⟨x, hx⟩ else 0
  set c : ℝ := OFin.inf' hOFin gExt
  set C : ℝ := OFin.sup' hOFin gExt
  have hc_le : ∀ x (hx : x ∈ O), c ≤ g ⟨x, hx⟩ := by
    intro x hx
    have hxMem : x ∈ OFin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hle := Finset.inf'_le gExt hxMem
    dsimp [gExt] at hle
    simp only [hx, ↓reduceDIte] at hle
    exact hle
  have hC_ge : ∀ x (hx : x ∈ O), g ⟨x, hx⟩ ≤ C := by
    intro x hx
    have hxMem : x ∈ OFin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hle := Finset.le_sup' gExt hxMem
    dsimp [gExt] at hle
    simp only [hx, ↓reduceDIte] at hle
    exact hle
  let uUnder : V → ℝ := boundaryUpdate O g (fun _ ↦ c)
  have huUnder_ge_c : ∀ y : V, c ≤ uUnder y := by
    intro y
    by_cases hy : y ∈ O
    · simp only [uUnder, boundaryUpdate_of_mem g _ hy]
      exact hc_le y hy
    · simp [uUnder, hy]
  have huUnder_mem : uUnder ∈ subsolutionsHom G O hdeg2 g := by
    refine ⟨?_, fun x hx ↦ boundaryUpdate_of_mem g _ hx⟩
    intro x hx
    simp only [uUnder, boundaryUpdate_of_notMem g _ hx]
    calc
      c = orderStatAvg G 1 le_rfl x (hdeg2 x hx) (fun _ ↦ c) :=
        (orderStatAvg_one_const G x (hdeg2 x hx) c).symm
      _ ≤ orderStatAvg G 1 le_rfl x (hdeg2 x hx) uUnder :=
        orderStatAvg_mono G le_rfl x (hdeg2 x hx) fun y _ ↦ huUnder_ge_c y
  refine ⟨⟨uUnder, huUnder_mem⟩, C, fun v hv x ↦ ?_⟩
  exact homo_comparison_principle G O hreach hdeg2 g hv.1
    (fun y hy ↦ (hv.2 y hy).le)
    (fun y hy ↦ (orderStatAvg_one_const G y (hdeg2 y hy) C).le)
    hC_ge x

/-- Theorem 5.4: assume `\eqref{eq:H1-reachability}` and
$\mathcal{O} \ne \emptyset$. Then $u(x) = \sup_{v \in \mathcal{S}_H} v(x)$ is the unique
solution to the homogeneous Dirichlet problem `\eqref{eq:H-M-A}`. -/
theorem homo_perron_existence_uniqueness [Finite V] [DecidableEq V] (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    (hreach : PluckingCondition G O)
    (hdeg2 : ∀ x ∉ O, 2 ≤ (G.neighborFinset x).card) (g : O → ℝ) (hO : O.Nonempty) :
    let u := perronSup (subsolutionsHom G O hdeg2 g)
    (∀ x (hx : x ∉ O), u x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) u) ∧
    (∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩) ∧
    (∀ w : V → ℝ,
      (∀ x (hx : x ∉ O), w x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) w) →
      (∀ x (hx : x ∈ O), w x = g ⟨x, hx⟩) → w = u) := by
  intro u
  set S := subsolutionsHom G O hdeg2 g
  obtain ⟨hne, C, hC⟩ := subsolutionsHom_nonempty_and_bddAbove G O hreach hdeg2 g hO
  have hval_ne : ∀ x : V, {r : ℝ | ∃ v ∈ S, v x = r}.Nonempty := by
    intro x
    obtain ⟨v₀, hv₀⟩ := hne
    exact ⟨v₀ x, v₀, hv₀, rfl⟩
  have hval_bdd : ∀ x : V, BddAbove {r : ℝ | ∃ v ∈ S, v x = r} := by
    intro x
    refine ⟨C, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact hC v hv x
  have hle_u : ∀ v ∈ S, ∀ x : V, v x ≤ u x := fun v hv x ↦
    le_csSup (hval_bdd x) ⟨v, hv, rfl⟩
  have hu_bdry : ∀ x (hx : x ∈ O), u x = g ⟨x, hx⟩ := by
    intro x hx
    apply le_antisymm
    · refine csSup_le (hval_ne x) ?_
      rintro r ⟨v, hv, rfl⟩
      exact (hv.2 x hx).le
    · obtain ⟨v₀, hv₀⟩ := hne
      exact (hv₀.2 x hx).symm.trans_le (hle_u v₀ hv₀ x)
  have hu_sub : ∀ x (hx : x ∉ O), u x ≤ orderStatAvg G 1 le_rfl x (hdeg2 x hx) u := by
    intro x hx
    refine csSup_le (hval_ne x) ?_
    rintro r ⟨v, hv, rfl⟩
    calc
      v x ≤ orderStatAvg G 1 le_rfl x (hdeg2 x hx) v := hv.1 x hx
      _ ≤ orderStatAvg G 1 le_rfl x (hdeg2 x hx) u :=
        orderStatAvg_mono G le_rfl x (hdeg2 x hx) fun y _ ↦ hle_u v hv y
  have hu_mem : u ∈ S := ⟨hu_sub, hu_bdry⟩
  have hu_int : ∀ x (hx : x ∉ O), u x = orderStatAvg G 1 le_rfl x (hdeg2 x hx) u := by
    intro xTilde hxTilde
    apply le_antisymm (hu_sub xTilde hxTilde)
    by_contra! hlt
    set δ : ℝ := orderStatAvg G 1 le_rfl xTilde (hdeg2 xTilde hxTilde) u - u xTilde
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    let uTilde : V → ℝ := bumpAt u xTilde δ
    have hu_le_uTilde : ∀ y : V, u y ≤ uTilde y := bumpAt_ge u xTilde hδ_pos.le
    have huTilde_mem : uTilde ∈ S := by
      refine ⟨?_, ?_⟩
      · intro y hy
        by_cases hyx : y = xTilde
        · subst hyx
          simp only [uTilde, bumpAt_self]
          have hcongr : orderStatAvg G 1 le_rfl y (hdeg2 y hy) uTilde =
              orderStatAvg G 1 le_rfl y (hdeg2 y hy) u := by
            refine orderStatAvg_congr G le_rfl y (hdeg2 y hy) fun z hz ↦ ?_
            have hzy : z ≠ y := fun h ↦ by
              rw [h, SimpleGraph.mem_neighborFinset] at hz
              exact G.loopless.irrefl y hz
            exact bumpAt_of_ne u δ hzy
          rw [hcongr]
          dsimp [δ]
          linarith
        · simp only [uTilde, bumpAt_of_ne u δ hyx]
          calc
            u y ≤ orderStatAvg G 1 le_rfl y (hdeg2 y hy) u := hu_sub y hy
            _ ≤ orderStatAvg G 1 le_rfl y (hdeg2 y hy) uTilde :=
              orderStatAvg_mono G le_rfl y (hdeg2 y hy) fun z _ ↦ hu_le_uTilde z
      · intro y hy
        have hyx : y ≠ xTilde := fun h ↦ hxTilde (h ▸ hy)
        simp only [uTilde, bumpAt_of_ne u δ hyx]
        exact hu_bdry y hy
    have hle_sup := hle_u uTilde huTilde_mem xTilde
    simp only [uTilde, bumpAt_self] at hle_sup
    linarith
  refine ⟨hu_int, hu_bdry, ?_⟩
  intro w hw_int hw_bdry
  exact homo_uniqueness G O hreach hdeg2 g hw_int hw_bdry hu_int hu_bdry

end HomogeneousPerron

end Papers.arxiv_2608_22580

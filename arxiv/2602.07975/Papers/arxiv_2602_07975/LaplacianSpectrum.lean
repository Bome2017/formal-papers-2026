module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2602_07975.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Laplacian Spectral Lower Bounds for Leader-Follower Networks

This module establishes uniform positive lower bounds on the nonzero eigenvalues of connected
undirected graph Laplacians and leader-follower matrices $\mathcal{H} = \mathcal{L} + \Delta$
under standard Lean axioms:

1. **Mohar's algebraic connectivity bound (`lambdaL`, `mohar_algebraicConnectivity_ge`,
   `nonzero_eigenvalue_lapMatrix_ge`)**: every nonzero eigenvalue of the combinatorial Laplacian of
   a connected simple graph on $N \ge 2$ vertices is at least $\lambda_L = \frac{4}{N(N-1)}$.
2. **Uniform positive lower bound on $\mathcal{H} = \mathcal{L} + \Delta$ (`lambdaH`,
   `nonzero_eigenvalue_lapMatrix_add_diag_ge`, `nonzero_eigenvalue_H_ge`,
   `nonzero_eigenvalue_H_sigma_ge`)**: for any $N \ge 1$, any undirected follower graph, and any
   $(0, 1)$-diagonal leader-pinning matrix $\Delta$, every nonzero eigenvalue of $\mathcal{H}$ is
   at least $\lambda_H = \frac{4}{N(N^2 - N + 4)}$.

## Main declarations (`Papers.arxiv_2602_07975`)

- `lambdaL`, `lambdaL_def`, `lambdaL_pos`, `mohar_algebraicConnectivity_ge`,
  `nonzero_eigenvalue_lapMatrix_ge`.
- `lambdaH`, `lambdaH_def`, `lambdaH_pos`, `lambdaH_le_one`, `lambdaH_antitone`,
  `lambdaH_lt_lambdaL`, `nonzero_eigenvalue_lapMatrix_add_diag_ge`, `nonzero_eigenvalue_H_ge`,
  `nonzero_eigenvalue_H_sigma_ge`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`), Section IV-B:
  - : `lambdaL`, `mohar_algebraicConnectivity_ge`,
    `nonzero_eigenvalue_lapMatrix_ge`.
  - : `lambdaH`, `lambdaH_pos`,
    `lambdaH_le_one`, `lambdaH_antitone`, `nonzero_eigenvalue_lapMatrix_add_diag_ge`,
    `nonzero_eigenvalue_H_ge`.
  - : `nonzero_eigenvalue_H_sigma_ge`.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2602_07975

/-! ### 1. Mohar's Algebraic Connectivity Lower Bound -/

section MoharBound

/-- Explicit positive lower bound $\lambda_L = \frac{4}{N(N-1)}$ on the nonzero Laplacian
eigenvalues of a connected simple graph on $N \ge 2$ vertices. -/
noncomputable def lambdaL (N : ℕ) : ℝ := 4 / ((N : ℝ) * ((N : ℝ) - 1))

/-- Definitional unfolding of `lambdaL`. -/
theorem lambdaL_def (N : ℕ) : lambdaL N = 4 / ((N : ℝ) * ((N : ℝ) - 1)) := by rfl

/-- Positivity of `lambdaL N` for all `N ≥ 2`. -/
theorem lambdaL_pos {N : ℕ} (hN : 2 ≤ N) : 0 < lambdaL N := by
  rw [lambdaL_def]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact div_pos (by norm_num) (mul_pos hN_pos hNm1_pos)

private lemma walk_diff_sq_le {V : Type*} (G : SimpleGraph V) (u : V → ℝ) {a b : V}
    (p : G.Walk a b) : (u a - u b) ^ 2 ≤
    (p.length : ℝ) * (p.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2).sum := by
  induction p with
  | nil => simp
  | @cons x y b _ q ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one,
      SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    set A := u x - u y; set B := u y - u b; set L : ℝ := (q.length : ℝ)
    set S : ℝ := (q.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2).sum
    rw [show u x - u b = A + B by ring]
    by_cases hq : q.length = 0
    · obtain rfl : y = b := SimpleGraph.Walk.eq_of_length_eq_zero hq
      have hS0 : 0 ≤ S := List.sum_nonneg fun z hz ↦ by
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz; exact sq_nonneg _
      rw [show B = 0 by simp [B], show L = 0 by simp [L, hq]]; nlinarith
    · have hmul : 0 ≤ L * ((L + 1) * (A ^ 2 + S) - (A + B) ^ 2) := by
        rw [show L * ((L + 1) * (A ^ 2 + S) - (A + B) ^ 2) =
          (L * A - B) ^ 2 + (L + 1) * (L * S - B ^ 2) by ring]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
      linarith [nonneg_of_mul_nonneg_right hmul (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq))]

private lemma two_mul_path_darts_sum_sq_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : 2 * (p.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2).sum ≤
    ∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
  classical
  let s₁ : Finset (V × V) := (p.darts.map SimpleGraph.Dart.toProd).toFinset
  let s₂ : Finset (V × V) := s₁.image Prod.swap
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [s₁, s₂, Finset.mem_image, List.mem_toFinset, List.mem_map] at hq1 hq2
    rcases hq1 with ⟨d₁, hd₁, rfl⟩; rcases hq2 with ⟨_, ⟨d₂, hd₂, rfl⟩, hswap⟩
    obtain rfl : d₁ = d₂.symm := SimpleGraph.Dart.ext _ _ hswap.symm
    obtain ⟨i₁, hi₁, h1⟩ := List.getElem_of_mem hd₁
    obtain ⟨i₂, hi₂, h2⟩ := List.getElem_of_mem hd₂
    have hi₁' : i₁ < p.edges.length := by simpa [SimpleGraph.Walk.edges] using hi₁
    have hi₂' : i₂ < p.edges.length := by simpa [SimpleGraph.Walk.edges] using hi₂
    have hedge : p.edges[i₁]'hi₁' = p.edges[i₂]'hi₂' := by
      simp only [SimpleGraph.Walk.edges, List.getElem_map, h1, h2, SimpleGraph.Dart.edge_symm]
    have hi_eq : i₁ = i₂ := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp
      hp.isTrail.edges_nodup) (a₁ := ⟨i₁, hi₁'⟩) (a₂ := ⟨i₂, hi₂'⟩) hedge)
    have hd_eq : p.darts[i₁]'hi₁ = p.darts[i₂]'hi₂ := by subst hi_eq; rfl
    rw [h1, h2] at hd_eq; exact d₂.symm_ne hd_eq
  have hsum1 : (p.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2).sum =
      ∑ q ∈ s₁, (u q.1 - u q.2) ^ 2 := by
    rw [show (p.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2) =
        (p.darts.map SimpleGraph.Dart.toProd).map fun q : V × V ↦ (u q.1 - u q.2) ^ 2 by
      simp [List.map_map, Function.comp_def], ← List.sum_toFinset _
      (hp.isTrail.edges_nodup.of_map _ |>.map SimpleGraph.Dart.toProd_injective)]
  have hsum2 : ∑ q ∈ s₂, (u q.1 - u q.2) ^ 2 = ∑ q ∈ s₁, (u q.1 - u q.2) ^ 2 := by
    rw [Finset.sum_image fun x _ y _ h ↦ Prod.swap_injective h]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; ring
  have hsub : s₁ ∪ s₂ ⊆ (Finset.univ ×ˢ Finset.univ).filter fun q : V × V ↦ G.Adj q.1 q.2 := by
    intro q hq; simp only [Finset.mem_union, s₁, s₂, Finset.mem_image, List.mem_toFinset,
      List.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with ⟨d, _, rfl⟩ | ⟨_, ⟨d, _, rfl⟩, rfl⟩ <;> [exact d.adj; exact d.adj.symm]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun q : V × V ↦ (u q.1 - u q.2) ^ 2) fun _ _ _ ↦ sq_nonneg _
  rw [Finset.sum_union hdisj, hsum2, ← two_mul, ← hsum1] at hle
  exact hle.trans_eq (by rw [Finset.sum_filter, Finset.sum_product])

private lemma max_sub_min_sq_ge_four_div {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (hu1 : ∑ x : Fin N, u x ^ 2 = 1) (hu0 : ∑ x : Fin N, u x = 0) :
    ∃ xPlus xMinus : Fin N, 4 / (N : ℝ) ≤ (u xPlus - u xMinus) ^ 2 := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  obtain ⟨xPlus, _, hxPlus⟩ := Finset.exists_mem_eq_sup' huniv u
  obtain ⟨xMinus, _, hxMinus⟩ := Finset.exists_mem_eq_inf' huniv u
  set Mmax := Finset.univ.sup' huniv u; set Mmin := Finset.univ.inf' huniv u
  have hle_max : ∀ x : Fin N, u x ≤ Mmax := fun x ↦ Finset.le_sup' u (mem_univ x)
  have hmin_le : ∀ x : Fin N, Mmin ≤ u x := fun x ↦ Finset.inf'_le u (mem_univ x)
  let P : Finset (Fin N) := Finset.univ.filter fun x ↦ 0 ≤ u x
  let Q : Finset (Fin N) := Finset.univ.filter fun x ↦ u x < 0
  have hPQ_disj : Disjoint P Q := Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ not_lt.mpr h1 h2
  have hPQ_union : P ∪ Q = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, Q]
    exact iff_true_intro (le_or_gt 0 (u x))
  have hcard_sum : (P.card : ℝ) + Q.card = N := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hPQ_disj, hPQ_union,
      Finset.card_univ, Fintype.card_fin] : P.card + Q.card = N)
  set Splus : ℝ := ∑ x ∈ P, u x
  have hS_eq : Splus = ∑ x ∈ Q, (-u x) := by
    have hsplit : ∑ x : Fin N, u x = (∑ x ∈ P, u x) + ∑ x ∈ Q, u x := by
      rw [← hPQ_union, Finset.sum_union hPQ_disj]
    rw [hu0] at hsplit; simp only [Splus, Finset.sum_neg_distrib]; linarith
  have hsq_P : ∑ x ∈ P, u x ^ 2 ≤ Mmax * Splus := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ by nlinarith [(Finset.mem_filter.mp hx).2, hle_max x]
  have hsq_Q : ∑ x ∈ Q, u x ^ 2 ≤ (-Mmin) * Splus := by
    rw [hS_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ by nlinarith [(Finset.mem_filter.mp hx).2, hmin_le x]
  have h1_le : 1 ≤ (Mmax - Mmin) * Splus := by
    linarith [show ∑ x : Fin N, u x ^ 2 = (∑ x ∈ P, u x ^ 2) + ∑ x ∈ Q, u x ^ 2 by
      rw [← hPQ_union, Finset.sum_union hPQ_disj]]
  have hS_le_P : Splus ≤ (P.card : ℝ) * Mmax :=
    (Finset.sum_le_sum fun x _ ↦ hle_max x).trans_eq (by simp [nsmul_eq_mul])
  have hS_le_Q : Splus ≤ (Q.card : ℝ) * (-Mmin) :=
    hS_eq ▸ (Finset.sum_le_sum fun x _ ↦ neg_le_neg (hmin_le x)).trans_eq (by simp [nsmul_eq_mul])
  have hdiff_ge : (N : ℝ) * Splus ≤ (P.card : ℝ) * (Q.card : ℝ) * (Mmax - Mmin) := by
    rw [← hcard_sum]; nlinarith
  have h4PQ : 4 * ((P.card : ℝ) * (Q.card : ℝ)) ≤ (N : ℝ) ^ 2 := by
    rw [← hcard_sum]; nlinarith [sq_nonneg ((P.card : ℝ) - (Q.card : ℝ))]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff_nn : 0 ≤ Mmax - Mmin := sub_nonneg.mpr ((hmin_le xPlus).trans (hle_max xPlus))
  have hchain : 4 * (N : ℝ) ≤ (N : ℝ) ^ 2 * (Mmax - Mmin) ^ 2 := by
    calc 4 * (N : ℝ) ≤ 4 * (N : ℝ) * ((Mmax - Mmin) * Splus) := by nlinarith
      _ = 4 * (Mmax - Mmin) * ((N : ℝ) * Splus) := by ring
      _ ≤ 4 * (Mmax - Mmin) * ((P.card : ℝ) * (Q.card : ℝ) * (Mmax - Mmin)) :=
          mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
      _ = (4 * ((P.card : ℝ) * (Q.card : ℝ))) * (Mmax - Mmin) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 * (Mmax - Mmin) ^ 2 := mul_le_mul_of_nonneg_right h4PQ (sq_nonneg _)
  exact ⟨xPlus, xMinus, by rw [← hxPlus, ← hxMinus, div_le_iff₀ hN_pos]; nlinarith⟩

/-- **Mohar's lower bound on algebraic connectivity**: for any connected simple graph on `N ≥ 2`
vertices, `lambdaL N ≤ G.algebraicConnectivity`. -/
theorem mohar_algebraicConnectivity_ge {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N))
    (hG : G.Connected) : lambdaL N ≤ G.algebraicConnectivity := by
  classical
  rw [lambdaL_def]
  have hN1 : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨u, hu1, hu0, heig⟩ := G.exists_unit_eigenvector_algebraicConnectivity
  have hquad : G.algebraicConnectivity =
      (1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N, if G.Adj x y then (u x - u y) ^ 2 else 0 := by
    have hdot : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.algebraicConnectivity := by
      rw [heig, dotProduct_smul, smul_eq_mul, show u ⬝ᵥ u = 1 by simpa [dotProduct, sq] using hu1,
        mul_one]
    rw [← hdot, ← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ u]; ring
  obtain ⟨xPlus, xMinus, hdiff⟩ := max_sub_min_sq_ge_four_div (by omega) hu1 hu0
  obtain ⟨w0⟩ := hG xPlus xMinus; let p := w0.toPath
  have hp_len : (p.1.length : ℝ) ≤ (N : ℝ) - 1 := by
    have : (p.1.length : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by simpa using p.2.length_lt)
    linarith
  have hsum_nonneg :
      0 ≤ (p.1.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2).sum :=
    List.sum_nonneg fun z hz ↦ by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz; exact sq_nonneg _
  have hdarts_le : (p.1.darts.map fun d : G.Dart ↦ (u d.toProd.1 - u d.toProd.2) ^ 2).sum ≤
      G.algebraicConnectivity := by linarith [two_mul_path_darts_sum_sq_le G u p.2]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hchain : 4 / (N : ℝ) ≤ ((N : ℝ) - 1) * G.algebraicConnectivity :=
    hdiff.trans ((walk_diff_sq_le G u p.1).trans
      (mul_le_mul hp_len hdarts_le hsum_nonneg hNm1_pos.le))
  rw [div_le_iff₀ (mul_pos hN_pos hNm1_pos)]; rw [div_le_iff₀ hN_pos] at hchain; linarith

/-- Every nonzero eigenvalue of the Laplacian of a connected simple graph on `N ≥ 2` vertices
is at least `lambdaL N`. -/
theorem nonzero_eigenvalue_lapMatrix_ge {N : ℕ} (hN : 2 ≤ N) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hG : G.Connected) {u : Fin N → ℝ} (hu : u ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (heig : G.lapMatrix ℝ *ᵥ u = μ • u) : lambdaL N ≤ μ := by
  have hsum : ∑ x : Fin N, u x = 0 := by
    have hdot : (1 : Fin N → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec,
        show (1 : Fin N → ℝ) ᵥ* G.lapMatrix ℝ = G.lapMatrix ℝ *ᵥ (1 : Fin N → ℝ) by
          rw [← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq],
        G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
    rw [heig, dotProduct_smul, smul_eq_mul] at hdot
    simpa [dotProduct] using (mul_eq_zero.mp hdot).resolve_left hμ
  exact (mohar_algebraicConnectivity_ge hN G hG).trans
    (G.algebraicConnectivity_le_of_eigenvector hu hsum heig)

end MoharBound

/-! ### 2. Uniform Positive Lower Bound on $\mathcal{H} = \mathcal{L} + \Delta$ -/

section LeaderFollowerLowerBound

/-- Uniform positive lower bound $\lambda_H = \frac{4}{N(N^2 - N + 4)}$ on the nonzero
eigenvalues of $\mathcal{H} = \mathcal{L} + \Delta$. -/
noncomputable def lambdaH (N : ℕ) : ℝ := 4 / ((N : ℝ) * ((N : ℝ) ^ 2 - N + 4))

/-- Definitional unfolding of `lambdaH`. -/
theorem lambdaH_def (N : ℕ) : lambdaH N = 4 / ((N : ℝ) * ((N : ℝ) ^ 2 - N + 4)) := by rfl

/-- Positivity of `lambdaH N` for all `N ≥ 1`. -/
theorem lambdaH_pos {N : ℕ} (hN : 0 < N) : 0 < lambdaH N := by
  rw [lambdaH_def]
  exact div_pos (by norm_num)
    (mul_pos (Nat.cast_pos.mpr hN) (by nlinarith [sq_nonneg ((N : ℝ) - 1 / 2)]))

/-- Upper bound `lambdaH N ≤ 1` for every natural number `N`. -/
theorem lambdaH_le_one (N : ℕ) : lambdaH N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [lambdaH_def]
  · rw [lambdaH_def]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    have hden : (4 : ℝ) ≤ (N : ℝ) * ((N : ℝ) ^ 2 - N + 4) := by nlinarith
    exact (div_le_one (by linarith)).mpr hden

private lemma lambdaH_antitone_pos {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hMN : M ≤ N) :
    lambdaH N ≤ lambdaH M := by
  rw [lambdaH_def, lambdaH_def]
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hM
  have hmn : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hdenM : (0 : ℝ) < (M : ℝ) * ((M : ℝ) ^ 2 - M + 4) := by
    nlinarith [sq_nonneg ((M : ℝ) - 1 / 2)]
  have hdenN : (0 : ℝ) < (N : ℝ) * ((N : ℝ) ^ 2 - N + 4) :=
    mul_pos (Nat.cast_pos.mpr hN) (by nlinarith [sq_nonneg ((N : ℝ) - 1 / 2)])
  have hden_le : (M : ℝ) * ((M : ℝ) ^ 2 - M + 4) ≤ (N : ℝ) * ((N : ℝ) ^ 2 - N + 4) := by
    have : (N : ℝ) * ((N : ℝ) ^ 2 - N + 4) - (M : ℝ) * ((M : ℝ) ^ 2 - M + 4) = ((N : ℝ) - M) *
        (((N : ℝ) - 1 / 2) ^ 2 + ((M : ℝ) - 1 / 2) ^ 2 + (N : ℝ) * M + 7 / 2) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hmn) (by positivity :
      0 ≤ ((N : ℝ) - 1 / 2) ^ 2 + ((M : ℝ) - 1 / 2) ^ 2 + (N : ℝ) * M + 7 / 2)]
  exact (div_le_div_iff₀ hdenN hdenM).mpr (by nlinarith)

/-- Antitonicity of `lambdaH` on positive integers: `1 ≤ M ≤ N → lambdaH N ≤ lambdaH M`. -/
theorem lambdaH_antitone {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) : lambdaH N ≤ lambdaH M :=
  lambdaH_antitone_pos hM (lt_of_lt_of_le hM hMN) hMN

/-- Strict comparison `lambdaH N < lambdaL N` for all `N ≥ 2`. -/
theorem lambdaH_lt_lambdaL {N : ℕ} (hN : 2 ≤ N) : lambdaH N < lambdaL N := by
  rw [lambdaH_def, lambdaL_def]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact div_lt_div_of_pos_left (by norm_num) (mul_pos hN_pos hNm1_pos) (by
    linarith [show 0 < (N : ℝ) * (((N : ℝ) - 1) ^ 2 + 4) by positivity,
      show (N : ℝ) * ((N : ℝ) ^ 2 - N + 4) - (N : ℝ) * ((N : ℝ) - 1) =
        (N : ℝ) * (((N : ℝ) - 1) ^ 2 + 4) by ring])

private lemma connected_step_homog_ineq {N : ℕ} (hN : 2 ≤ N) {m Z s : ℝ}
    (hZ : 0 ≤ Z) (hs : (N : ℝ) * s ^ 2 ≤ ((N : ℝ) - 1) * Z) :
    lambdaH N * ((N : ℝ) * m ^ 2 + Z) ≤ lambdaL N * Z + (m + s) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set n : ℝ := (N : ℝ); have hn_pos : 0 < n := by linarith
  have hnm1_pos : 0 < n - 1 := by linarith
  set lamL : ℝ := 4 / (n * (n - 1))
  have hlamL_pos : 0 < lamL := div_pos (by norm_num) (mul_pos hn_pos hnm1_pos)
  have hlamL1_pos : 0 < lamL + 1 := by linarith
  rw [lambdaH_def, lambdaL_def]
  have hid : lamL * Z + (m + s) ^ 2 - (4 / (n * (n ^ 2 - n + 4))) * (n * m ^ 2 + Z) =
      (m + (lamL + 1) * s) ^ 2 / (lamL + 1) +
        (lamL / n) * ((n - 1) * Z - n * s ^ 2) + (lamL ^ 2 / (n * (lamL + 1))) * Z := by
    dsimp [lamL]; field_simp [hn_pos.ne', hnm1_pos.ne']; ring
  linarith [show 0 ≤ (m + (lamL + 1) * s) ^ 2 / (lamL + 1) by positivity,
    mul_nonneg (div_pos hlamL_pos hn_pos).le (sub_nonneg.mpr hs),
    show 0 ≤ (lamL ^ 2 / (n * (lamL + 1))) * Z by positivity]

private lemma nonzero_eigenvalue_H_ge_of_connected {N : ℕ} (hN : 0 < N)
    (G : Digraph (Fin (N + 1))) (hsymm : (followerDigraph G).IsSymmetric)
    (hconn : (followerDigraph G).toSimpleGraphInclusive.Connected)
    {u : Fin N → ℝ} (hu : u ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (heig : leaderFollowerMatrix G *ᵥ u = μ • u) : lambdaH N ≤ μ := by
  classical
  by_cases hN1 : N = 1
  · subst hN1
    have hu0 : u 0 ≠ 0 := fun h ↦ hu (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
    have hrow := congrFun heig 0
    rw [leaderFollowerMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
      adjEntry_eq_zero (by simp), sub_self, mul_zero, zero_add] at hrow
    have hpin : adjEntry G (0 : Fin 1).succ 0 = μ := mul_right_cancel₀ hu0 hrow
    have hpin_one : adjEntry G (0 : Fin 1).succ 0 = 1 := by
      by_cases hadj : G.Adj 0 (0 : Fin 1).succ
      · exact adjEntry_eq_one (Fin.succ_ne_zero 0) hadj
      · exfalso; rw [adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj h)] at hpin; exact hμ hpin.symm
    rw [← hpin, hpin_one, lambdaH_def]; norm_num
  · have hN2 : 2 ≤ N := by omega
    by_cases hpin0 : ∀ i : Fin N, adjEntry G i.succ 0 = 0
    · have hdiag0 : leaderPinningDiag G = 0 := by
        ext i j; by_cases hij : i = j
        · rw [hij, leaderPinningDiag_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
            hpin0 j, Matrix.zero_apply]
        · simp [leaderPinningDiag_apply, hij]
      rw [leaderFollowerMatrix_def, followerLaplacian_eq_lapMatrix G hsymm, hdiag0,
        add_zero] at heig
      exact (lambdaH_lt_lambdaL hN2).le.trans
        (nonzero_eigenvalue_lapMatrix_ge hN2 _ hconn hu hμ heig)
    · push Not at hpin0; obtain ⟨i₀, hi₀⟩ := hpin0
      have hi₀_one : adjEntry G i₀.succ 0 = 1 := by
        by_cases hadj : G.Adj 0 i₀.succ
        · exact adjEntry_eq_one (Fin.succ_ne_zero i₀) hadj
        · exfalso; exact hi₀ (adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj h))
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      set m : ℝ := (∑ i : Fin N, u i) / N; let zeta : Fin N → ℝ := fun i ↦ u i - m
      have hzeta_sum : ∑ i : Fin N, zeta i = 0 := by
        simp only [zeta, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, m]; rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
      set Z : ℝ := ∑ i : Fin N, zeta i ^ 2
      have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hu_sq_eq : ∑ i : Fin N, u i ^ 2 = (N : ℝ) * m ^ 2 + Z := by
        simp_rw [show ∀ i : Fin N, u i = m + zeta i from fun i ↦ by simp [zeta], add_sq,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, hzeta_sum, mul_zero, add_zero, Z]
      have hu_sq_pos : 0 < (N : ℝ) * m ^ 2 + Z := by
        rw [← hu_sq_eq]; obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
      have hquad_u : u ⬝ᵥ (leaderFollowerMatrix G *ᵥ u) = μ * ((N : ℝ) * m ^ 2 + Z) := by
        rw [heig, dotProduct_smul, smul_eq_mul, ← hu_sq_eq]; simp only [dotProduct, sq]
      have hzeta_i₀_sq : (N : ℝ) * zeta i₀ ^ 2 ≤ ((N : ℝ) - 1) * Z := by
        have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i₀) (f := zeta)
        rw [show ∑ j ∈ Finset.univ.erase i₀, zeta j = -zeta i₀ by
            linarith [Finset.add_sum_erase Finset.univ zeta (mem_univ i₀), hzeta_sum], neg_sq,
          show ((Finset.univ.erase i₀).card : ℝ) = (N : ℝ) - 1 by
            rw [Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one],
          show ∑ j ∈ Finset.univ.erase i₀, zeta j ^ 2 = Z - zeta i₀ ^ 2 by
            linarith [Finset.add_sum_erase Finset.univ (fun j ↦ zeta j ^ 2) (mem_univ i₀)]] at hcs
        linarith
      let HG := (followerDigraph G).toSimpleGraphInclusive
      have hlap_eq : u ⬝ᵥ (followerLaplacian G *ᵥ u) = zeta ⬝ᵥ (HG.lapMatrix ℝ *ᵥ zeta) := by
        rw [followerLaplacian_eq_lapMatrix G hsymm]
        have hconst0 : HG.lapMatrix ℝ *ᵥ (m • (1 : Fin N → ℝ)) = 0 := by
          rw [Matrix.mulVec_smul, HG.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero]
        have hdot_const : (m • (1 : Fin N → ℝ)) ⬝ᵥ (HG.lapMatrix ℝ *ᵥ zeta) = 0 := by
          rw [Matrix.dotProduct_mulVec, show (m • (1 : Fin N → ℝ)) ᵥ* HG.lapMatrix ℝ =
            HG.lapMatrix ℝ *ᵥ (m • (1 : Fin N → ℝ)) by
            rw [← Matrix.mulVec_transpose, (HG.isSymm_lapMatrix ℝ).eq], hconst0, zero_dotProduct]
        rw [show u = zeta + m • (1 : Fin N → ℝ) by ext i; simp [zeta], Matrix.mulVec_add,
          hconst0, add_zero, add_dotProduct, hdot_const, add_zero]
      have hray : lambdaL N * Z ≤ zeta ⬝ᵥ (HG.lapMatrix ℝ *ᵥ zeta) :=
        (mul_le_mul_of_nonneg_right (mohar_algebraicConnectivity_ge hN2 HG hconn) hZ_nn).trans
          (HG.algebraicConnectivity_mul_sum_sq_le_lapMatrix hzeta_sum)
      have hpin_ge : (m + zeta i₀) ^ 2 ≤ ∑ i : Fin N, adjEntry G i.succ 0 * u i ^ 2 := by
        have hle_sum := Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (adjEntry_nonneg G i.succ 0) (sq_nonneg (u i))) (mem_univ i₀)
        rw [hi₀_one, one_mul] at hle_sum; rwa [← show u i₀ = m + zeta i₀ by simp [zeta]]
      exact le_of_mul_le_mul_right (by
        linarith [dotProduct_leaderFollowerMatrix_mulVec_eq G hsymm u,
          connected_step_homog_ineq hN2 (m := m) hZ_nn hzeta_i₀_sq]) hu_sq_pos

/-- **Uniform lower bound for nonzero eigenvalues of `leaderFollowerMatrix G`**: for any digraph
`G` on `Fin (N + 1)` with symmetric follower subgraph, every nonzero eigenvalue `μ` of
`leaderFollowerMatrix G` satisfies `lambdaH N ≤ μ`. -/
theorem nonzero_eigenvalue_H_ge {N : ℕ} (G : Digraph (Fin (N + 1)))
    (hsymm : (followerDigraph G).IsSymmetric) {u : Fin N → ℝ} (hu : u ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (heig : leaderFollowerMatrix G *ᵥ u = μ • u) : lambdaH N ≤ μ := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
  let HG := (followerDigraph G).toSimpleGraphInclusive; let c := HG.connectedComponentMk x₀
  let instFin : Fintype c := Fintype.ofFinite c; set M := Fintype.card c
  have hx₀_mem : x₀ ∈ c := rfl; have hM_pos : 0 < M := Fintype.card_pos_iff.mpr ⟨⟨x₀, hx₀_mem⟩⟩
  have hM_le : M ≤ N := by
    simpa [M] using Fintype.card_le_of_injective (Subtype.val : c → Fin N) Subtype.coe_injective
  let e : Fin M ≃ c := (Fintype.equivFin c).symm
  let phi : Fin (M + 1) → Fin (N + 1) := Fin.cases 0 fun k ↦ (e k).1.succ
  let Gc : Digraph (Fin (M + 1)) := ⟨fun a b ↦ G.Adj (phi a) (phi b)⟩
  have hGc_symm : (followerDigraph Gc).IsSymmetric := by
    intro a b hadj; rw [followerDigraph_adj] at hadj ⊢
    exact (followerDigraph_adj G _ _).mp (hsymm ((followerDigraph_adj G _ _).mpr hadj))
  let iso : (followerDigraph Gc).toSimpleGraphInclusive ≃g c.toSimpleGraph := ⟨e, by
      intro k1 k2
      have he_inj : ∀ a b : Fin M, (e a).1 = (e b).1 ↔ a = b :=
        fun a b ↦ (Subtype.coe_injective.comp e.injective).eq_iff
      change HG.Adj (e k1).1 (e k2).1 ↔ (followerDigraph Gc).toSimpleGraphInclusive.Adj k1 k2
      simp only [HG, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        followerDigraph_adj, Gc, phi, Fin.cases_succ, ne_eq, he_inj]⟩
  let uc : Fin M → ℝ := fun k ↦ u (e k).1
  have huc_ne : uc ≠ 0 := fun h0 ↦ hx₀ (by simpa [uc] using congrFun h0 (e.symm ⟨x₀, hx₀_mem⟩))
  have huc_eig : leaderFollowerMatrix Gc *ᵥ uc = μ • uc := by
    ext k; have hrow := congrFun heig (e k).1
    rw [leaderFollowerMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    have hnot_mem : ∀ j : Fin N, j ∉ c → adjEntry G (e k).1.succ j.succ = 0 := by
      intro j hj; by_cases hij : (e k).1 = j
      · subst hij; exact absurd (e k).2 hj
      · by_cases hadj : G.Adj j.succ (e k).1.succ
        · exact absurd (c.mem_supp_of_adj_mem_supp (e k).2
            ⟨hij, Or.inr ((followerDigraph_adj G _ _).mpr hadj)⟩) hj
        · exact adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj h)
    let s : Finset (Fin N) := Finset.univ.filter (· ∈ c)
    have hsum_restrict : (∑ j : Fin N, adjEntry G (e k).1.succ j.succ * (u (e k).1 - u j)) =
        ∑ l : Fin M, adjEntry Gc k.succ l.succ * (uc k - uc l) := by
      have hsub1 : (∑ j : Fin N, adjEntry G (e k).1.succ j.succ * (u (e k).1 - u j)) =
          ∑ j ∈ s, adjEntry G (e k).1.succ j.succ * (u (e k).1 - u j) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
          rw [hnot_mem j (by simpa [s] using hj), zero_mul]).symm
      have hsub2 : (∑ j ∈ s, adjEntry G (e k).1.succ j.succ * (u (e k).1 - u j)) =
          ∑ j : c, adjEntry G (e k).1.succ j.1.succ * (u (e k).1 - u j.1) := by
        rw [← Finset.sum_coe_sort s fun j ↦ adjEntry G (e k).1.succ j.succ * (u (e k).1 - u j)]
        exact Fintype.sum_equiv ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
          fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨mem_univ _, y.2⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ fun _ ↦ rfl
      rw [hsub1, hsub2]
      refine (Fintype.sum_equiv e _ _ fun l ↦ ?_).symm
      by_cases hkl : k = l
      · subst hkl; simp
      · have hne1 : k.succ ≠ l.succ := Fin.succ_inj.ne.mpr hkl
        have hne2 : (e k).1.succ ≠ (e l).1.succ :=
          Fin.succ_inj.ne.mpr fun h ↦ hkl (e.injective (Subtype.ext h))
        by_cases hadj : G.Adj (e l).1.succ (e k).1.succ
        · rw [(adjEntry_eq_one (G := Gc) hne1 hadj).trans (adjEntry_eq_one hne2 hadj).symm]
        · rw [(adjEntry_eq_zero (G := Gc) (fun ⟨_, h⟩ ↦ hadj h)).trans
            (adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj h)).symm]
    have hpin_eq : adjEntry Gc k.succ 0 = adjEntry G (e k).1.succ 0 := by
      by_cases hadj : G.Adj 0 (e k).1.succ
      · exact (adjEntry_eq_one (G := Gc) (Fin.succ_ne_zero k) hadj).trans
          (adjEntry_eq_one (Fin.succ_ne_zero _) hadj).symm
      · exact (adjEntry_eq_zero (G := Gc) (fun ⟨_, h⟩ ↦ hadj h)).trans
          (adjEntry_eq_zero (fun ⟨_, h⟩ ↦ hadj h)).symm
    rw [← hsum_restrict, hpin_eq]; exact hrow
  exact (lambdaH_antitone hM_pos hM_le).trans
    (nonzero_eigenvalue_H_ge_of_connected hM_pos Gc hGc_symm
      (iso.connected_iff.mpr c.connected_toSimpleGraph) huc_ne hμ huc_eig)

/-- **Uniform lower bound for nonzero eigenvalues of `G.lapMatrix ℝ + Matrix.diagonal d`**: for
any simple graph `G` on `Fin N` and any `(0, 1)`-diagonal vector `d`, every nonzero eigenvalue `μ`
of `G.lapMatrix ℝ + Matrix.diagonal d` satisfies `lambdaH N ≤ μ`. -/
theorem nonzero_eigenvalue_lapMatrix_add_diag_ge {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : Fin N → ℝ}
    (hd : ∀ i : Fin N, d i = 0 ∨ d i = 1) {u : Fin N → ℝ} (hu : u ≠ 0)
    {μ : ℝ} (hμ : μ ≠ 0)
    (heig : (G.lapMatrix ℝ + Matrix.diagonal d) *ᵥ u = μ • u) : lambdaH N ≤ μ := by
  classical
  let D : Digraph (Fin (N + 1)) :=
    ⟨Fin.cases (Fin.cases False fun j ↦ d j = 1) fun i ↦ Fin.cases False fun j ↦ G.Adj i j⟩
  have hsymm : (followerDigraph D).IsSymmetric := by
    intro i j hij; rw [followerDigraph_adj] at hij ⊢; exact hij.symm
  have hSG : (followerDigraph D).toSimpleGraphInclusive = G := by
    ext i j
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, followerDigraph_adj, D,
      Fin.cases_succ]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun hji ↦ hji.symm, fun h ↦ ⟨G.ne_of_adj h, Or.inl h⟩⟩
  have hlap : followerLaplacian D = G.lapMatrix ℝ := by
    rw [followerLaplacian_eq_lapMatrix D hsymm]; congr 1
  have hpin : leaderPinningDiag D = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [leaderPinningDiag_apply, Matrix.diagonal_apply_eq,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      rcases hd i with h0 | h1
      · rw [h0]; exact adjEntry_eq_zero fun ⟨_, h⟩ ↦ by
          change d i = 1 at h; linarith
      · rw [h1]; exact adjEntry_eq_one (Fin.succ_ne_zero i) h1
    · simp [leaderPinningDiag_apply, hij]
  have hHD : leaderFollowerMatrix D = G.lapMatrix ℝ + Matrix.diagonal d := by
    rw [leaderFollowerMatrix_def, hlap, hpin]
  exact nonzero_eigenvalue_H_ge D hsymm hu hμ (hHD.symm ▸ heig)

/-- Uniform eigenvalue lower bound along the switching signal for all `t ≥ 0`. -/
theorem nonzero_eigenvalue_H_sigma_ge {N n₀ : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (hund : IsUndirectedFollowerGraph net S) {t : ℝ} (ht : 0 ≤ t)
    {u : Fin N → ℝ} (hu : u ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    (heig : leaderFollowerMatrix (net.graph (S.mode t)) *ᵥ u = μ • u) : lambdaH N ≤ μ :=
  nonzero_eigenvalue_H_ge (net.graph (S.mode t))
    (isUndirectedFollowerGraph_iff.mp hund t ht) hu hμ heig

end LeaderFollowerLowerBound

end Papers.arxiv_2602_07975

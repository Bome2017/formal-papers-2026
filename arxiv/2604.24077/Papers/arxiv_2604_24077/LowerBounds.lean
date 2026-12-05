module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongzhang Chen, Jianxi Li, Yongtao Li, Lele
   Liu, Bo Ning, "An exponentially small gap of the Perron vector on independent sets",
   arXiv:2604.24077, https://arxiv.org/abs/2604.24077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24077.GapIdentities
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower Bounds on the Independent-Set Perron-Mass Gap

This module formalizes Section 5 of Chen–Li–Li–Liu–Ning (`arXiv:2604.24077`) under standard Lean
axioms, establishing exponential and local-distance lower bounds on `1 / 2 - G.perronMass S` and
illustrating their behavior on balanced complete multipartite graphs:

1. **Global exponential lower bound (`thm-lower`)**: `theorem_lower_explicit` proves
   `Real.exp (-3 * n * Real.log n) ≤ 1 / 2 - G.perronMass S` (and `theorem_lower_explicit_lt`
   proves strict `<`) for every connected non-bipartite finite graph `G` of order `n` and
   independent set `S`, yielding `theorem_lower`.
2. **Complete `k`-partite illustration**: for `completeEquipartiteGraph k m`, exact formulas for
   connectivity, chromatic number `k`, spectral radius `(k - 1) * m`, constant Perron vector
   `1 / √(k * m)`, independent part Perron mass `1 / k`, diameter `2` (`2 ≤ m`), and the
   Rayleigh lower bound `2 / (((k - 1) * m)^4 * (k * m)) ≤ perronComplRayleigh`.
3. **Local weighted lower bound (`thm:local`)**: `theorem_local` proves
   `(1 / n) * ∑ uv ∈ E(Sᶜ), λ ^ (-(dist u v* + dist v v* + 1)) ≤ 1 / 2 - G.perronMass S`.
4. **Diameter-chromatic corollary (`cor:radius`)**: `corollary_radius` deduces
   `Nat.choose (k - 1) 2 / (n * λ ^ (2 * D + 1)) ≤ 1 / 2 - G.perronMass S` for connected graphs
   of chromatic number `k ≥ 3`.
5. **Coarse order-chromatic corollary (`cor:coarse`)**: `corollary_coarse` deduces
   `(k - 2) / n ^ (2 * n - 2 * k + 5) < 1 / 2 - G.perronMass S` for connected graphs of chromatic
   number `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2604_24077

open SimpleGraph
open scoped Matrix

/-! ### 1. Global Exponential Lower Bound (`thm-lower`) -/

section GlobalLowerBound

private lemma card_ge_three_of_not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) : 3 ≤ Fintype.card V := by
  by_contra! hlt
  exact hnb (G.colorable_of_fintype.mono (by omega : Fintype.card V ≤ 2))

private lemma diam_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.diam < Fintype.card V := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hG.exists_path_of_dist u v
  rw [← huv, ← hlen]
  exact hp.length_lt

private lemma one_le_diam {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : 1 ≤ G.diam := by
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  exact Nat.one_le_iff_ne_zero.mpr (G.diam_ne_zero_of_ediam_ne_top hed)

private lemma adjSpectralRadius_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius < (Fintype.card V : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hmax : (G.maxDegree : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_lt.mpr G.maxDegree_lt_card_verts
  exact G.adjSpectralRadius_le_maxDegree.trans_lt hmax

private lemma exists_adj_compl_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) {S : Set V} (hS : G.IsIndepSet S) :
    ∃ u ∈ (Sᶜ : Set V), ∃ v ∈ (Sᶜ : Set V), G.Adj u v := by
  have hnot : ¬ G.IsIndepSet (Sᶜ : Set V) := by
    intro hSc
    refine hnb (IsBipartiteWith.isBipartite (s := S) (t := Sᶜ)
      ⟨disjoint_compl_right, fun u v huv ↦ ?_⟩)
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact absurd huv (hS hu hv huv.ne)
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd huv (hSc hu hv huv.ne)
  simp only [isIndepSet_iff, Set.Pairwise] at hnot
  push Not at hnot
  obtain ⟨u, hu, v, hv, -, hadj⟩ := hnot
  exact ⟨u, hu, v, hv, hadj⟩

private lemma two_mul_perronComplEdgeSum_le_perronComplRayleigh {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : Set V} (hS : G.IsIndepSet S) :
    2 * G.perronComplEdgeSum S ≤ G.perronComplRayleigh S := by
  let q := G.perronComplRayleigh S
  let σ := G.perronMass S
  let lam := G.adjSpectralRadius
  let E := G.perronComplEdgeSum S
  have hlam_pos : 0 < lam := hG.adjSpectralRadius_pos_of_nontrivial
  have hq_nn : 0 ≤ q := G.perronComplRayleigh_nonneg S
  have hq_le : q ≤ lam := hG.perronComplRayleigh_le_adjSpectralRadius S
  have hE_nn : 0 ≤ E := G.perronComplEdgeSum_nonneg S
  have hσ_nn : 0 ≤ σ := G.perronMass_nonneg S
  have hden1 : 0 < 4 * lam - 2 * q := by linarith
  have hden2 : 0 < lam + 2 * E := by linarith
  have hid1 : 1 / 2 - σ = q / (4 * lam - 2 * q) := theorem_identity hG hS
  have hid2 : 1 / 2 - σ = (1 / lam) * E := theorem_sum_uv hG hS
  have hq_sum : q * (lam + 2 * E) = 4 * lam * E := by
    have heq : q / (4 * lam - 2 * q) = (1 / lam) * E := hid1.symm.trans hid2
    rw [div_eq_iff hden1.ne'] at heq
    have heq' : q * lam = E * (4 * lam - 2 * q) := by
      calc q * lam = ((1 / lam) * E * (4 * lam - 2 * q)) * lam := by rw [← heq]
        _ = E * (4 * lam - 2 * q) := by field_simp [hlam_pos.ne']
    linarith
  have h1mσ : 2 * lam * (1 - σ) = lam + 2 * E := by
    have hmul : 2 * lam * (1 / 2 - σ) = 2 * lam * ((1 / lam) * E) :=
      congrArg (2 * lam * ·) hid2
    have hr : 2 * lam * ((1 / lam) * E) = 2 * E := by field_simp [hlam_pos.ne']
    linarith
  have hprod_eq : q * (1 - σ) = 2 * E := by
    have hmul : 2 * lam * (q * (1 - σ)) = 2 * lam * (2 * E) := by
      calc 2 * lam * (q * (1 - σ))
          = q * (2 * lam * (1 - σ)) := by ring
        _ = q * (lam + 2 * E) := by rw [h1mσ]
        _ = 4 * lam * E := hq_sum
        _ = 2 * lam * (2 * E) := by ring
    exact mul_left_cancel₀ (by positivity : (2 * lam : ℝ) ≠ 0) hmul
  have h1mσ_le : 1 - σ ≤ 1 := by linarith
  exact hprod_eq.symm.trans_le (mul_le_of_le_one_right hq_nn h1mσ_le)

private lemma inv_pow_diam_mul_sqrt_le_perronVector {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (w : V) :
    1 / (G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V)) ≤ G.perronVector w := by
  have : Nonempty V := hG.nonempty
  obtain ⟨vStar, hvStar⟩ := hG.exists_max_perronVector
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hcard_pos
  have hvStar_pos : 0 < G.perronVector vStar := hG.perronVector_pos vStar
  have hsq : (1 / Real.sqrt (Fintype.card V)) ^ 2 ≤ G.perronVector vStar ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hcard_pos.le]
    exact hG.inv_card_le_max_perronVector_sq hvStar
  have hvStar_ge : 1 / Real.sqrt (Fintype.card V) ≤ G.perronVector vStar := by
    nlinarith [one_div_pos.mpr hsqrt_pos]
  have hdist : G.dist vStar w ≤ G.diam :=
    G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG)
  have hlam1 : 1 ≤ G.adjSpectralRadius := hG.one_le_adjSpectralRadius_of_nontrivial
  have hpow_le : G.adjSpectralRadius ^ G.dist vStar w ≤ G.adjSpectralRadius ^ G.diam :=
    pow_le_pow_right₀ hlam1 hdist
  have hpow_dist_pos : 0 < G.adjSpectralRadius ^ G.dist vStar w :=
    pow_pos hG.adjSpectralRadius_pos_of_nontrivial _
  have hpow_diam_pos : 0 < G.adjSpectralRadius ^ G.diam :=
    pow_pos hG.adjSpectralRadius_pos_of_nontrivial _
  calc 1 / (G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V))
      = (1 / Real.sqrt (Fintype.card V)) / G.adjSpectralRadius ^ G.diam := by ring
    _ ≤ G.perronVector vStar / G.adjSpectralRadius ^ G.diam :=
        div_le_div_of_nonneg_right hvStar_ge hpow_diam_pos.le
    _ ≤ G.perronVector vStar / G.adjSpectralRadius ^ G.dist vStar w :=
        div_le_div_of_nonneg_left hvStar_pos.le hpow_dist_pos hpow_le
    _ ≤ G.perronVector w := hG.perronVector_dist_lower_bound vStar w

private lemma two_div_pow_diam_mul_card_le_perronComplRayleigh {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite)
    {S : Set V} (hS : G.IsIndepSet S) :
    2 / (G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card V : ℝ)) ≤
      G.perronComplRayleigh S := by
  classical
  have hcard_ge : 3 ≤ Fintype.card V := card_ge_three_of_not_isBipartite hnb
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu, v, hv, hadj⟩ := exists_adj_compl_of_not_isBipartite hnb hS
  have hu_ge := inv_pow_diam_mul_sqrt_le_perronVector hG u
  have hv_ge := inv_pow_diam_mul_sqrt_le_perronVector hG v
  have hden_pos : 0 < G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V) :=
    mul_pos (pow_pos hG.adjSpectralRadius_pos_of_nontrivial _)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have hprod :
      1 / (G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card V : ℝ)) ≤
        G.perronVector u * G.perronVector v := by
    have hmul :
        (1 / (G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V))) *
            (1 / (G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V))) ≤
          G.perronVector u * G.perronVector v :=
      mul_le_mul hu_ge hv_ge (one_div_nonneg.mpr hden_pos.le) (hG.perronVector_pos u).le
    have hid :
        (1 / (G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V))) *
            (1 / (G.adjSpectralRadius ^ G.diam * Real.sqrt (Fintype.card V))) =
          1 / (G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card V : ℝ)) := by
      have hsq : Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) = Fintype.card V :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      rw [one_div_mul_one_div, mul_mul_mul_comm, ← pow_add, ← two_mul, hsq]
    exact hid ▸ hmul
  have hedge : G.perronVector u * G.perronVector v ≤ G.perronComplEdgeSum S := by
    rw [G.perronComplEdgeSum_eq_sum_edgeFinset S]
    let e : Sym2 (Sᶜ : Set V) := s(⟨u, hu⟩, ⟨v, hv⟩)
    have he : e ∈ (G.induce (Sᶜ : Set V)).edgeFinset :=
      (G.induce (Sᶜ : Set V)).mem_edgeFinset.mpr hadj
    have hle := Finset.single_le_sum
      (f := Sym2.lift ⟨fun a b : (Sᶜ : Set V) ↦ G.perronVector a.1 * G.perronVector b.1,
        fun _ _ ↦ mul_comm _ _⟩)
      (fun e' _ ↦ by
        induction e' using Sym2.ind with
        | _ a b => exact mul_nonneg (hG.perronVector_pos a.1).le (hG.perronVector_pos b.1).le)
      he
    simpa [e] using hle
  calc 2 / (G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card V : ℝ))
      = 2 * (1 / (G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card V : ℝ))) := by ring
    _ ≤ 2 * (G.perronVector u * G.perronVector v) := mul_le_mul_of_nonneg_left hprod zero_le_two
    _ ≤ 2 * G.perronComplEdgeSum S := mul_le_mul_of_nonneg_left hedge zero_le_two
    _ ≤ G.perronComplRayleigh S := two_mul_perronComplEdgeSum_le_perronComplRayleigh hG hS

/-- Explicit strict exponential lower bound for Theorem 5.1: for any
connected non-bipartite finite graph `G` of order `n` and any independent set `S`,
`Real.exp (-3 * n * Real.log n) < 1 / 2 - G.perronMass S`. -/
theorem theorem_lower_explicit_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hnb : ¬ G.IsBipartite) (S : Set V)
    (hS : G.IsIndepSet S) :
    Real.exp (-3 * (Fintype.card V : ℝ) * Real.log (Fintype.card V)) <
      1 / 2 - G.perronMass S := by
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := card_ge_three_of_not_isBipartite hnb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hD_pos : 1 ≤ G.diam := one_le_diam hG
  have hD_lt : G.diam < n := diam_lt_card hG
  have hlam_ge1 : 1 ≤ G.adjSpectralRadius := hG.one_le_adjSpectralRadius_of_nontrivial
  have hlam_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hlam_lt : G.adjSpectralRadius < (n : ℝ) := adjSpectralRadius_lt_card hG
  have hpow_lt : G.adjSpectralRadius ^ (2 * G.diam) < (n : ℝ) ^ (2 * n) := by
    calc G.adjSpectralRadius ^ (2 * G.diam)
        < (n : ℝ) ^ (2 * G.diam) := pow_lt_pow_left₀ hlam_lt hlam_pos.le (by omega)
      _ ≤ (n : ℝ) ^ (2 * n) := pow_le_pow_right₀ hn1.le (by omega)
  have hden_lt :
      G.adjSpectralRadius ^ (2 * G.diam) * (n : ℝ) < (n : ℝ) ^ (2 * n + 1) := by
    calc G.adjSpectralRadius ^ (2 * G.diam) * (n : ℝ)
        < (n : ℝ) ^ (2 * n) * (n : ℝ) := mul_lt_mul_of_pos_right hpow_lt hn_pos
      _ = (n : ℝ) ^ (2 * n + 1) := by rw [pow_succ]
  have hq_gt : 2 / (n : ℝ) ^ (2 * n + 1) < G.perronComplRayleigh S := by
    have hq_ge := two_div_pow_diam_mul_card_le_perronComplRayleigh hG hnb hS
    have hden_pos : 0 < G.adjSpectralRadius ^ (2 * G.diam) * (n : ℝ) :=
      mul_pos (pow_pos hlam_pos _) hn_pos
    exact (div_lt_div_of_pos_left zero_lt_two hden_pos hden_lt).trans_le hq_ge
  have hq_pos : 0 < G.perronComplRayleigh S :=
    lt_trans (div_pos zero_lt_two (pow_pos hn_pos _)) hq_gt
  have hq_nn : 0 ≤ G.perronComplRayleigh S := hq_pos.le
  have hq_le : G.perronComplRayleigh S ≤ G.adjSpectralRadius :=
    hG.perronComplRayleigh_le_adjSpectralRadius S
  have hden4_pos : 0 < 4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S := by linarith
  have hden4_lt : 4 * G.adjSpectralRadius - 2 * G.perronComplRayleigh S < 4 * (n : ℝ) := by
    linarith
  have hgap_gt : G.perronComplRayleigh S / (4 * (n : ℝ)) < 1 / 2 - G.perronMass S := by
    rw [theorem_identity hG hS]
    exact div_lt_div_of_pos_left hq_pos hden4_pos hden4_lt
  have hpoly_lt : 1 / (2 * (n : ℝ) ^ (2 * n + 2)) < G.perronComplRayleigh S / (4 * (n : ℝ)) := by
    have h1 : (2 / (n : ℝ) ^ (2 * n + 1)) / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ) ^ (2 * n + 2)) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_succ]
      field_simp [hn_pos.ne']
      ring
    rw [← h1]
    exact div_lt_div_of_pos_right hq_gt (by positivity)
  have hexp_eq :
      Real.exp (-3 * (n : ℝ) * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ (3 * n) := by
    have harg : -3 * (n : ℝ) * Real.log (n : ℝ) = -(((3 * n : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      push_cast
      ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
  have hpow_cmp : 2 * (n : ℝ) ^ (2 * n + 2) < (n : ℝ) ^ (3 * n) := by
    have hn2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    calc 2 * (n : ℝ) ^ (2 * n + 2)
        < (n : ℝ) * (n : ℝ) ^ (2 * n + 2) :=
          mul_lt_mul_of_pos_right hn2 (pow_pos hn_pos _)
      _ = (n : ℝ) ^ (2 * n + 3) := by rw [← pow_succ']
      _ ≤ (n : ℝ) ^ (3 * n) := pow_le_pow_right₀ hn1.le (by omega)
  have hexp_lt :
      Real.exp (-3 * (n : ℝ) * Real.log (n : ℝ)) < 1 / (2 * (n : ℝ) ^ (2 * n + 2)) := by
    rw [hexp_eq]
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) hpow_cmp
  exact hexp_lt.trans (hpoly_lt.trans hgap_gt)

/-- Explicit exponential lower bound (Theorem 5.1): for any connected
non-bipartite finite graph `G` of order `n` and any independent set `S`,
`Real.exp (-3 * n * Real.log n) ≤ 1 / 2 - G.perronMass S`. -/
theorem theorem_lower_explicit {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hnb : ¬ G.IsBipartite) (S : Set V) (hS : G.IsIndepSet S) :
    Real.exp (-3 * (Fintype.card V : ℝ) * Real.log (Fintype.card V)) ≤
      1 / 2 - G.perronMass S :=
  (theorem_lower_explicit_lt G hG hnb S hS).le

/-- **Theorem 5.1**: there exists an absolute constant `C > 0` such that
every connected non-bipartite finite graph `G` of order `n` and independent set `S` satisfy
`Real.exp (-C * n * Real.log n) ≤ 1 / 2 - G.perronMass S`. -/
theorem theorem_lower.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → ¬ G.IsBipartite → ∀ S : Set V, G.IsIndepSet S →
          Real.exp (-C * (Fintype.card V : ℝ) * Real.log (Fintype.card V)) ≤
            1 / 2 - G.perronMass S :=
  ⟨3, by norm_num, fun {V} _ G _ hG hnb S hS ↦ theorem_lower_explicit G hG hnb S hS⟩

end GlobalLowerBound

/-! ### 2. Complete `k`-Partite Illustration (`K_{m,...,m}`) -/

section CompleteEquipartiteIllustration

/-- For `2 ≤ k` and `1 ≤ m`, the complete equipartite graph `completeEquipartiteGraph k m` is
connected. -/
theorem completeEquipartiteGraph_connected {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (completeEquipartiteGraph k m).Connected := by
  have : Nonempty (Fin k × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, hm⟩)⟩
  refine Connected.mk fun u v ↦ ?_
  by_cases h1 : u.1 = v.1
  · let j : Fin k := if u.1.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj : j ≠ u.1 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [j] at hval
      split_ifs at hval with h0
      · change 1 = u.1.1 at hval
        omega
      · change 0 = u.1.1 at hval
        exact h0 hval.symm
    let w : Fin k × Fin m := (j, ⟨0, hm⟩)
    have huw : (completeEquipartiteGraph k m).Adj u w := by
      simp [w, hj.symm]
    have hwv : (completeEquipartiteGraph k m).Adj w v := by
      simp [w, ← h1, hj]
    exact ⟨huw.toWalk.append hwv.toWalk⟩
  · exact ⟨(show (completeEquipartiteGraph k m).Adj u v from h1).toWalk⟩

/-- For `1 ≤ m`, the chromatic number of `completeEquipartiteGraph k m` is `k`. -/
theorem completeEquipartiteGraph_chromaticNumber_eq {k m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph k m).chromaticNumber = k := by
  rw [chromaticNumber_congr completeEquipartiteGraph.completeMultipartiteGraph,
    completeMultipartiteGraph.chromaticNumber _ (fun _ ↦ ⟨0, hm⟩), Fintype.card_fin]

/-- For `3 ≤ k` and `1 ≤ m`, `completeEquipartiteGraph k m` is non-bipartite. -/
theorem completeEquipartiteGraph_not_isBipartite {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    ¬ (completeEquipartiteGraph k m).IsBipartite := by
  rw [← chromaticNumber_le_two_iff_isBipartite, completeEquipartiteGraph_chromaticNumber_eq hm]
  exact_mod_cast (by omega : ¬ k ≤ 2)

/-- For `2 ≤ k` and `1 ≤ m`, the adjacency spectral radius of `completeEquipartiteGraph k m` is
`((k - 1 : ℕ) : ℝ) * m`. -/
theorem completeEquipartiteGraph_adjSpectralRadius {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (completeEquipartiteGraph k m).adjSpectralRadius = ((k - 1 : ℕ) : ℝ) * (m : ℝ) := by
  have : Nonempty (Fin k × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, hm⟩)⟩
  rw [adjSpectralRadius_eq_adjEigenvalues_zero, adjEigenvalues_completeEquipartiteGraph hk hm]
  simp

/-- For `2 ≤ k` and `1 ≤ m`, the canonical unit Perron vector of `completeEquipartiteGraph k m`
is constant `1 / √(k * m)`. -/
theorem completeEquipartiteGraph_perronVector {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (completeEquipartiteGraph k m).perronVector = fun _ ↦ 1 / Real.sqrt ((k : ℝ) * (m : ℝ)) := by
  ext v
  simpa [Fintype.card_prod] using
    (completeEquipartiteGraph_connected hk hm).perronVector_eq_of_isRegularOfDegree
      (isRegularOfDegree_completeEquipartiteGraph k m) v

/-- Every part `{v : Fin k × Fin m | v.1 = i}` is an independent set of
`completeEquipartiteGraph k m`. -/
theorem isIndepSet_completeEquipartiteGraph_part (k m : ℕ) (i : Fin k) :
    (completeEquipartiteGraph k m).IsIndepSet {v : Fin k × Fin m | v.1 = i} := by
  intro u hu v hv _ hadj
  exact hadj (hu.trans hv.symm)

/-- For `2 ≤ k` and `1 ≤ m`, any part `{v : Fin k × Fin m | v.1 = i}` has Perron mass `1 / k`
and gap `1 / 2 - 1 / k`. -/
theorem completeEquipartiteGraph_perronMass_part {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (i : Fin k) :
    (completeEquipartiteGraph k m).perronMass {v : Fin k × Fin m | v.1 = i} = 1 / (k : ℝ) ∧
      1 / 2 - (completeEquipartiteGraph k m).perronMass {v : Fin k × Fin m | v.1 = i} =
        1 / 2 - 1 / (k : ℝ) := by
  let S_fin : Finset (Fin k × Fin m) := ({i} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin m))
  have hS_coe : (S_fin : Set (Fin k × Fin m)) = {v : Fin k × Fin m | v.1 = i} := by
    ext v
    simp only [S_fin, Finset.coe_product, Finset.coe_singleton, Finset.coe_univ,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq]
  have hcard : S_fin.card = m := by simp [S_fin]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmass :
      (completeEquipartiteGraph k m).perronMass {v : Fin k × Fin m | v.1 = i} = 1 / (k : ℝ) := by
    rw [← hS_coe, perronMass_finset, completeEquipartiteGraph_perronVector hk hm]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, div_pow, one_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) * (m : ℝ))]
    field_simp [hk_ne, hm_ne]
  exact ⟨hmass, by rw [hmass]⟩

/-- For `2 ≤ k` and `1 ≤ m`, `(completeEquipartiteGraph k m).diam ≤ 2`. -/
theorem completeEquipartiteGraph_diam_le {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (completeEquipartiteGraph k m).diam ≤ 2 := by
  rw [diam]
  refine ENat.toNat_le_of_le_natCast (ediam_le_of_edist_le fun u v ↦ ?_)
  by_cases h1 : u.1 = v.1
  · let j : Fin k := if u.1.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj : j ≠ u.1 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only [j] at hval
      split_ifs at hval with h0
      · change 1 = u.1.1 at hval
        omega
      · change 0 = u.1.1 at hval
        exact h0 hval.symm
    let w : Fin k × Fin m := (j, ⟨0, hm⟩)
    have huw : (completeEquipartiteGraph k m).Adj u w := by
      simp [w, hj.symm]
    have hwv : (completeEquipartiteGraph k m).Adj w v := by
      simp [w, ← h1, hj]
    exact (Walk.cons huw (Walk.cons hwv .nil)).edist_le
  · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by decide)

/-- For `2 ≤ k` and `2 ≤ m`, the diameter of `completeEquipartiteGraph k m` equals `2`. -/
theorem completeEquipartiteGraph_diam {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (completeEquipartiteGraph k m).diam = 2 := by
  have hm1 : 1 ≤ m := by omega
  have hconn := completeEquipartiteGraph_connected hk hm1
  have : Nonempty (Fin k × Fin m) := hconn.nonempty
  have hed : (completeEquipartiteGraph k m).ediam ≠ ⊤ :=
    (completeEquipartiteGraph k m).connected_iff_ediam_ne_top.mp hconn
  refine le_antisymm (completeEquipartiteGraph_diam_le hk hm1) ?_
  let u : Fin k × Fin m := (⟨0, by omega⟩, ⟨0, hm1⟩)
  let v : Fin k × Fin m := (⟨0, by omega⟩, ⟨1, hm⟩)
  have huv : u ≠ v := fun h ↦ by
    have hval := congrArg (fun x : Fin k × Fin m ↦ x.2.1) h
    simp [u, v] at hval
  have hnadj : ¬ (completeEquipartiteGraph k m).Adj u v := by simp [u, v]
  have hlt := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
  exact (Nat.succ_le_of_lt hlt).trans ((completeEquipartiteGraph k m).dist_le_diam hed)

/-- Rayleigh lower bound for `completeEquipartiteGraph k m` (`3 ≤ k`, `1 ≤ m`, corresponding to
`q ≥ 2 λ^(-2D) / n` at `D = 2`):
`2 / (((k - 1 : ℝ) * m) ^ 4 * (k * m)) ≤ G.perronComplRayleigh S`. -/
theorem completeEquipartiteGraph_complRayleigh_lower {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (i : Fin k) :
    2 / ((((k : ℝ) - 1) * (m : ℝ)) ^ 4 * ((k : ℝ) * (m : ℝ))) ≤
      (completeEquipartiteGraph k m).perronComplRayleigh {v : Fin k × Fin m | v.1 = i} := by
  set G := completeEquipartiteGraph k m
  have hconn := completeEquipartiteGraph_connected (by omega : 2 ≤ k) hm
  have hnb := completeEquipartiteGraph_not_isBipartite hk hm
  have hS := isIndepSet_completeEquipartiteGraph_part k m i
  have hbase := two_div_pow_diam_mul_card_le_perronComplRayleigh hconn hnb hS
  have hlam_eq : G.adjSpectralRadius = ((k : ℝ) - 1) * (m : ℝ) := by
    rw [completeEquipartiteGraph_adjSpectralRadius (by omega) hm,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hlam1 : 1 ≤ ((k : ℝ) - 1) * (m : ℝ) := by
    have hk' : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hdiam : 2 * G.diam ≤ 4 := by
    have h : G.diam ≤ 2 := completeEquipartiteGraph_diam_le (by omega : 2 ≤ k) hm
    omega
  have hcard : (Fintype.card (Fin k × Fin m) : ℝ) = (k : ℝ) * (m : ℝ) := by
    simp [Fintype.card_prod]
  have hpow :
      G.adjSpectralRadius ^ (2 * G.diam) ≤ (((k : ℝ) - 1) * (m : ℝ)) ^ 4 := by
    rw [hlam_eq]
    exact pow_le_pow_right₀ hlam1 hdiam
  have hden_le :
      G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card (Fin k × Fin m) : ℝ) ≤
        (((k : ℝ) - 1) * (m : ℝ)) ^ 4 * ((k : ℝ) * (m : ℝ)) := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hden_pos :
      0 < G.adjSpectralRadius ^ (2 * G.diam) * (Fintype.card (Fin k × Fin m) : ℝ) := by
    rw [hlam_eq, hcard]
    positivity
  exact (div_le_div_of_nonneg_left zero_le_two hden_pos hden_le).trans hbase

end CompleteEquipartiteIllustration

/-! ### 3. Local Weighted Lower Bound (`thm:local`) -/

section LocalLowerBound

/-- **Theorem 5.2**: for any nontrivial connected finite graph `G` of order
`n`, independent set `S`, and maximum Perron-entry vertex `vStar`,
`(1 / n) * ∑ uv ∈ E(Sᶜ), λ ^ (-(dist u v* + dist v v* + 1)) ≤ 1 / 2 - G.perronMass S`. -/
theorem theorem_local {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S)
    [Fintype (G.induce (Sᶜ : Set V)).edgeSet] {vStar : V}
    (hvStar : ∀ v : V, G.perronVector v ≤ G.perronVector vStar) :
    (1 / (Fintype.card V : ℝ)) *
        ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
          Sym2.lift
            ⟨fun u v ↦ (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹,
              fun _ _ ↦ by ring_nf⟩ e ≤
      1 / 2 - G.perronMass S := by
  have : Nonempty V := hG.nonempty
  have hlam_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvStar_sq := hG.inv_card_le_max_perronVector_sq hvStar
  have hsum_le :
      (1 / (Fintype.card V : ℝ)) *
          ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
            Sym2.lift
              ⟨fun u v ↦ (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹,
                fun _ _ ↦ by ring_nf⟩ e ≤
        (1 / G.adjSpectralRadius) * G.perronComplEdgeSum S := by
    rw [G.perronComplEdgeSum_eq_sum_edgeFinset S, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have hu : G.perronVector vStar / G.adjSpectralRadius ^ G.dist u.1 vStar ≤
          G.perronVector u.1 := by
        simpa [G.dist_comm] using hG.perronVector_dist_lower_bound vStar u.1
      have hv : G.perronVector vStar / G.adjSpectralRadius ^ G.dist v.1 vStar ≤
          G.perronVector v.1 := by
        simpa [G.dist_comm] using hG.perronVector_dist_lower_bound vStar v.1
      have hu_nn : 0 ≤ G.perronVector vStar / G.adjSpectralRadius ^ G.dist u.1 vStar :=
        div_nonneg (hG.perronVector_pos vStar).le (pow_nonneg hlam_pos.le _)
      have hprod :
          (G.perronVector vStar / G.adjSpectralRadius ^ G.dist u.1 vStar) *
              (G.perronVector vStar / G.adjSpectralRadius ^ G.dist v.1 vStar) ≤
            G.perronVector u.1 * G.perronVector v.1 :=
        mul_le_mul hu hv (div_nonneg (hG.perronVector_pos vStar).le (pow_nonneg hlam_pos.le _))
          (hG.perronVector_pos u.1).le
      have hlhs :
          (G.perronVector vStar / G.adjSpectralRadius ^ G.dist u.1 vStar) *
              (G.perronVector vStar / G.adjSpectralRadius ^ G.dist v.1 vStar) =
            G.perronVector vStar ^ 2 /
              G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar) := by
        rw [pow_add]
        ring
      have hpow_pos :
          0 < G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar) :=
        pow_pos hlam_pos _
      have hinv :
          (1 / (Fintype.card V : ℝ)) /
              G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar) ≤
            G.perronVector u.1 * G.perronVector v.1 :=
        (div_le_div_of_nonneg_right hvStar_sq hpow_pos.le).trans (hlhs ▸ hprod)
      have hmul :
          (1 / G.adjSpectralRadius) *
              ((1 / (Fintype.card V : ℝ)) /
                G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar)) ≤
            (1 / G.adjSpectralRadius) * (G.perronVector u.1 * G.perronVector v.1) :=
        mul_le_mul_of_nonneg_left hinv (one_div_nonneg.mpr hlam_pos.le)
      have hid :
          (1 / G.adjSpectralRadius) *
              ((1 / (Fintype.card V : ℝ)) /
                G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar)) =
            (1 / (Fintype.card V : ℝ)) *
              (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹ := by
        rw [pow_succ]
        field_simp [hlam_pos.ne', hcard_pos.ne']
      exact hid ▸ hmul
  exact hsum_le.trans_eq (theorem_sum_uv hG hS).symm

end LocalLowerBound

/-! ### 4. Diameter–Chromatic and Coarse Corollaries (`cor:radius`, `cor:coarse`) -/

section ChromaticCorollaries

private lemma le_chromaticNumber_induce_compl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) {k : ℕ} (hk : 1 ≤ k) (hχ : (k : ℕ∞) ≤ G.chromaticNumber) :
    ((k - 1 : ℕ) : ℕ∞) ≤ (G.induce (Sᶜ : Set V)).chromaticNumber := by
  by_contra! hlt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 = m + 1 := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero] at hlt
      exact absurd hlt (not_lt.mpr zero_le)
    · exact ⟨k - 2, by omega⟩
  rw [hm, Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt
  obtain ⟨C⟩ := hlt
  have hcol : G.Colorable (m + 1) := by
    classical
    refine ⟨Coloring.mk
      (fun v ↦ if hv : v ∈ S then Fin.last m else (C ⟨v, hv⟩).castSucc) ?_⟩
    intro u v huv
    split_ifs with hu hv hv
    · exact absurd huv (hS hu hv huv.ne)
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact (Fin.castSucc_injective m).ne (C.valid huv)
  have hle : G.chromaticNumber ≤ (m + 1 : ℕ) := hcol.chromaticNumber_le
  have hle' : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := hχ.trans (hm ▸ hle)
  have hk_le : k ≤ k - 1 := Nat.cast_le.mp hle'
  omega

private lemma card_le_of_chromaticNumber_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hχ : G.chromaticNumber = k) : k ≤ Fintype.card V := by
  have hle : (k : ℕ∞) ≤ Fintype.card V := by
    rw [← hχ]
    exact G.colorable_of_fintype.chromaticNumber_le
  exact Nat.cast_le.mp hle

private lemma exists_vertexCritical_subset_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsIndepSet S) {k : ℕ} (hk : 1 ≤ k) (hχ : G.chromaticNumber = k) :
    ∃ U : Set V, U ⊆ (Sᶜ : Set V) ∧ (G.induce U).IsVertexCritical (k - 1) := by
  have hsub := le_chromaticNumber_induce_compl hS hk (hχ ▸ le_rfl)
  obtain ⟨W, hW⟩ := exists_isVertexCritical_induce_of_le_chromaticNumber hsub
  let U : Set V := {v : V | ∃ hv : v ∈ (Sᶜ : Set V), (⟨v, hv⟩ : (Sᶜ : Set V)) ∈ W}
  let e : (G.induce (Sᶜ : Set V)).induce W ≃g G.induce U :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨U, fun _ h ↦ h.1, hW.of_iso e⟩

/-- **Corollary 5.3**: for a connected finite graph `G` of order `n`,
diameter `D`, chromatic number `k ≥ 3`, and independent set `S`,
`Nat.choose (k - 1) 2 / (n * λ ^ (2 * D + 1)) ≤ 1 / 2 - G.perronMass S`. -/
theorem corollary_radius {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) {k : ℕ} (hk : 3 ≤ k)
    (hχ : G.chromaticNumber = k) :
    (Nat.choose (k - 1) 2 : ℝ) /
        ((Fintype.card V : ℝ) * G.adjSpectralRadius ^ (2 * G.diam + 1)) ≤
      1 / 2 - G.perronMass S := by
  classical
  have hk_card : k ≤ Fintype.card V := card_le_of_chromaticNumber_eq hχ
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨vStar, hvStar⟩ := hG.exists_max_perronVector
  obtain ⟨U, hU_sub, hU_crit⟩ := exists_vertexCritical_subset_compl hS (by omega) hχ
  let H := G.induce U
  have hdeg : ∀ x : U, k - 2 ≤ H.degree x := fun x ↦ by
    have h := hU_crit.pred_le_degree (by omega : 1 ≤ k - 1) x
    omega
  have hcardU : k - 1 ≤ Fintype.card U := card_le_of_chromaticNumber_eq hU_crit.chromaticNumber_eq
  have h2edges : 2 * Nat.choose (k - 1) 2 ≤ 2 * H.edgeFinset.card := by
    have hshake : ∑ x : U, H.degree x = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have hsum_deg : (k - 1) * (k - 2) ≤ ∑ x : U, H.degree x := by
      calc (k - 1) * (k - 2)
          ≤ Fintype.card U * (k - 2) := Nat.mul_le_mul_right _ hcardU
        _ = ∑ _x : U, (k - 2) := by simp [Finset.sum_const]
        _ ≤ ∑ x : U, H.degree x := Finset.sum_le_sum fun x _ ↦ hdeg x
    have hch : 2 * Nat.choose (k - 1) 2 = (k - 1) * (k - 2) := by
      rw [Nat.choose_two_right, show (k - 1) - 1 = k - 2 by omega]
      exact Nat.mul_div_cancel' (k - 1).even_mul_pred_self.two_dvd
    omega
  have hH_edges : Nat.choose (k - 1) 2 ≤ H.edgeFinset.card := by omega
  let f : U → (Sᶜ : Set V) := fun x ↦ ⟨x.1, hU_sub x.2⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : (Sᶜ : Set V) ↦ z.1) h)
  have hGC_edges : Nat.choose (k - 1) 2 ≤ (G.induce (Sᶜ : Set V)).edgeFinset.card := by
    refine hH_edges.trans ?_
    let img := H.edgeFinset.image (Sym2.map f)
    have himg_card : img.card = H.edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective hf_inj)
    rw [← himg_card]
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := H.mem_edgeFinset.mp he'
      exact (G.induce (Sᶜ : Set V)).mem_edgeFinset.mpr hadj
  have hed : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  have hlam1 : 1 ≤ G.adjSpectralRadius := hG.one_le_adjSpectralRadius_of_nontrivial
  have hlam_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm_ge :
      ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) *
          (G.adjSpectralRadius ^ (2 * G.diam + 1))⁻¹ ≤
        ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
          Sym2.lift
            ⟨fun u v ↦ (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹,
              fun _ _ ↦ by ring_nf⟩ e := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.lift_mk]
      have hdu : G.dist u.1 vStar ≤ G.diam := G.dist_le_diam hed
      have hdv : G.dist v.1 vStar ≤ G.diam := G.dist_le_diam hed
      have hexp : G.dist u.1 vStar + G.dist v.1 vStar + 1 ≤ 2 * G.diam + 1 := by omega
      have hpow_le :
          G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1) ≤
            G.adjSpectralRadius ^ (2 * G.diam + 1) :=
        pow_le_pow_right₀ hlam1 hexp
      have hpow_pos :
          0 < G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1) :=
        pow_pos hlam_pos _
      exact inv_anti₀ hpow_pos hpow_le
  have hch_real : (Nat.choose (k - 1) 2 : ℝ) ≤ ((G.induce (Sᶜ : Set V)).edgeFinset.card : ℝ) :=
    Nat.cast_le.mpr hGC_edges
  have hdiv :
      (Nat.choose (k - 1) 2 : ℝ) /
          ((Fintype.card V : ℝ) * G.adjSpectralRadius ^ (2 * G.diam + 1)) ≤
        (1 / (Fintype.card V : ℝ)) *
          ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset,
            Sym2.lift
              ⟨fun u v ↦ (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹,
                fun _ _ ↦ by ring_nf⟩ e := by
    have hlhs :
        (Nat.choose (k - 1) 2 : ℝ) /
            ((Fintype.card V : ℝ) * G.adjSpectralRadius ^ (2 * G.diam + 1)) =
          (1 / (Fintype.card V : ℝ)) *
            ((Nat.choose (k - 1) 2 : ℝ) * (G.adjSpectralRadius ^ (2 * G.diam + 1))⁻¹) := by
      ring
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hcard_pos.le)
    exact (mul_le_mul_of_nonneg_right hch_real (inv_nonneg.mpr (pow_nonneg hlam_pos.le _))).trans
      hterm_ge
  exact hdiv.trans (theorem_local G hG hS hvStar)

/-- **Corollary 5.4**: for a connected finite graph `G` of order `n`,
chromatic number `k ≥ 3`, and independent set `S`,
`((k - 2 : ℕ) : ℝ) / n ^ (2 * n - 2 * k + 5) < 1 / 2 - G.perronMass S`. -/
theorem corollary_coarse {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {S : Set V} (hS : G.IsIndepSet S) {k : ℕ} (hk : 3 ≤ k)
    (hχ : G.chromaticNumber = k) :
    ((k - 2 : ℕ) : ℝ) / (Fintype.card V : ℝ) ^ (2 * Fintype.card V - 2 * k + 5) <
      1 / 2 - G.perronMass S := by
  classical
  let n := Fintype.card V
  have hk_card : k ≤ n := card_le_of_chromaticNumber_eq hχ
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨vStar, hvStar⟩ := hG.exists_max_perronVector
  obtain ⟨U, hU_sub, hU_crit⟩ := exists_vertexCritical_subset_compl hS (by omega) hχ
  let H := G.induce U
  have hcardU : k - 1 ≤ Fintype.card U := card_le_of_chromaticNumber_eq hU_crit.chromaticNumber_eq
  have hU_ne : (Finset.univ : Finset U).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀, -, hu₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun x : U ↦ G.dist x.1 vStar) hU_ne
  let d := G.dist u₀.1 vStar
  have hd_add : d + Fintype.card U ≤ n := by
    obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist vStar u₀.1
    have hp_len' : p.length = d := by simpa [d, G.dist_comm] using hp_len
    let g : Fin d → V := fun i ↦ p.getVert i.1
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hi : i.1 ≤ p.length := by omega
      have hj : j.1 ≤ p.length := by omega
      exact Fin.ext (hp_path.getVert_injOn hi hj hij)
    have hg_notMem : ∀ i : Fin d, g i ∉ U := by
      intro i hiU
      have hi_le : i.1 ≤ p.length := by omega
      have hdist_le : G.dist (g i) vStar ≤ i.1 := by
        rw [G.dist_comm]
        have hw := G.dist_le (p.take i.1)
        rwa [Walk.take_length, Nat.min_eq_left hi_le] at hw
      have hmin := hu₀_min ⟨g i, hiU⟩ (Finset.mem_univ _)
      dsimp only at hmin
      omega
    let T : Finset V := Finset.univ.image g
    let Ufin : Finset V := U.toFinset
    have hdisj : Disjoint T Ufin := by
      rw [Finset.disjoint_left]
      intro v hvT hvU
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvT
      exact hg_notMem i ((Set.mem_toFinset).mp hvU)
    have hT_card : T.card = d := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    have hU_card : Ufin.card = Fintype.card U := Set.toFinset_card U
    have hunion : (T ∪ Ufin).card ≤ n := by
      simpa [n] using Finset.card_le_univ (T ∪ Ufin)
    rw [Finset.card_union_of_disjoint hdisj, hT_card, hU_card] at hunion
    exact hunion
  have hd_le : d ≤ n - k + 1 := by omega
  have hdeg_u₀ : k - 2 ≤ (H.neighborFinset u₀).card := by
    rw [H.card_neighborFinset_eq_degree]
    have h := hU_crit.pred_le_degree (by omega : 1 ≤ k - 1) u₀
    omega
  let uSc : (Sᶜ : Set V) := ⟨u₀.1, hU_sub u₀.2⟩
  let φ : U → Sym2 (Sᶜ : Set V) := fun w ↦ s(uSc, ⟨w.1, hU_sub w.2⟩)
  have hφ_inj : Set.InjOn φ (H.neighborFinset u₀) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, H.mem_neighborFinset] at hw₁ hw₂
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext (congrArg (fun z : (Sᶜ : Set V) ↦ z.1) h2)
    · exact absurd (Subtype.ext (congrArg (fun z : (Sᶜ : Set V) ↦ z.1) h1) : u₀ = w₂) hw₂.ne
  have hφ_mem : ∀ w ∈ H.neighborFinset u₀, φ w ∈ (G.induce (Sᶜ : Set V)).edgeFinset := by
    intro w hw
    have hadj : H.Adj u₀ w := (H.mem_neighborFinset u₀ w).mp hw
    exact (G.induce (Sᶜ : Set V)).mem_edgeFinset.mpr hadj
  have hlam1 : 1 ≤ G.adjSpectralRadius := hG.one_le_adjSpectralRadius_of_nontrivial
  have hlam_pos : 0 < G.adjSpectralRadius := hG.adjSpectralRadius_pos_of_nontrivial
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let term : Sym2 (Sᶜ : Set V) → ℝ := Sym2.lift
    ⟨fun u v ↦ (G.adjSpectralRadius ^ (G.dist u.1 vStar + G.dist v.1 vStar + 1))⁻¹,
      fun _ _ ↦ by ring_nf⟩
  have hterm_nn : ∀ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset, 0 ≤ term e := fun e _ ↦ by
    induction e using Sym2.ind with
    | _ a b => exact inv_nonneg.mpr (pow_nonneg hlam_pos.le _)
  let img := (H.neighborFinset u₀).image φ
  have himg_sub : img ⊆ (G.induce (Sᶜ : Set V)).edgeFinset := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact hφ_mem w hw
  have hsum_sub : ∑ e ∈ img, term e ≤ ∑ e ∈ (G.induce (Sᶜ : Set V)).edgeFinset, term e :=
    Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e he _ ↦ hterm_nn e he
  have hsum_img :
      ((k - 2 : ℕ) : ℝ) * (G.adjSpectralRadius ^ (2 * n - 2 * k + 4))⁻¹ ≤ ∑ e ∈ img, term e := by
    rw [Finset.sum_image (fun w₁ hw₁ w₂ hw₂ h ↦ hφ_inj hw₁ hw₂ h)]
    have hlow : ∀ w ∈ H.neighborFinset u₀,
        (G.adjSpectralRadius ^ (2 * n - 2 * k + 4))⁻¹ ≤ term (φ w) := by
      intro w hw
      have hadj : G.Adj u₀.1 w.1 := (H.mem_neighborFinset u₀ w).mp hw
      have hdw : G.dist w.1 vStar ≤ d + 1 := by
        have htri := hG.dist_triangle (u := w.1) (v := u₀.1) (w := vStar)
        have hw1 : G.dist w.1 u₀.1 = 1 := G.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      have hexp : G.dist u₀.1 vStar + G.dist w.1 vStar + 1 ≤ 2 * n - 2 * k + 4 := by
        change d + G.dist w.1 vStar + 1 ≤ 2 * n - 2 * k + 4
        omega
      have hpow_le := pow_le_pow_right₀ hlam1 hexp
      have hpow_pos := pow_pos hlam_pos (G.dist u₀.1 vStar + G.dist w.1 vStar + 1)
      simpa [term, φ, uSc] using inv_anti₀ hpow_pos hpow_le
    calc ((k - 2 : ℕ) : ℝ) * (G.adjSpectralRadius ^ (2 * n - 2 * k + 4))⁻¹
        ≤ ((H.neighborFinset u₀).card : ℝ) * (G.adjSpectralRadius ^ (2 * n - 2 * k + 4))⁻¹ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_u₀)
            (inv_nonneg.mpr (pow_nonneg hlam_pos.le _))
      _ = ∑ _w ∈ H.neighborFinset u₀, (G.adjSpectralRadius ^ (2 * n - 2 * k + 4))⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ H.neighborFinset u₀, term (φ w) := Finset.sum_le_sum hlow
  have hge_lam :
      ((k - 2 : ℕ) : ℝ) / ((n : ℝ) * G.adjSpectralRadius ^ (2 * n - 2 * k + 4)) ≤
        1 / 2 - G.perronMass S := by
    have h1 :
        ((k - 2 : ℕ) : ℝ) / ((n : ℝ) * G.adjSpectralRadius ^ (2 * n - 2 * k + 4)) =
          (1 / (n : ℝ)) *
            (((k - 2 : ℕ) : ℝ) * (G.adjSpectralRadius ^ (2 * n - 2 * k + 4))⁻¹) := by
      ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (hsum_img.trans hsum_sub)
      (one_div_nonneg.mpr hn_pos.le)).trans (theorem_local G hG hS hvStar)
  have hlam_lt : G.adjSpectralRadius < (n : ℝ) := adjSpectralRadius_lt_card hG
  have hexp_pos : 0 < 2 * n - 2 * k + 4 := by omega
  have hpow_lt :
      G.adjSpectralRadius ^ (2 * n - 2 * k + 4) < (n : ℝ) ^ (2 * n - 2 * k + 4) :=
    pow_lt_pow_left₀ hlam_lt hlam_pos.le hexp_pos.ne'
  have hden_lt :
      (n : ℝ) * G.adjSpectralRadius ^ (2 * n - 2 * k + 4) < (n : ℝ) ^ (2 * n - 2 * k + 5) := by
    calc (n : ℝ) * G.adjSpectralRadius ^ (2 * n - 2 * k + 4)
        < (n : ℝ) * (n : ℝ) ^ (2 * n - 2 * k + 4) := mul_lt_mul_of_pos_left hpow_lt hn_pos
      _ = (n : ℝ) ^ ((2 * n - 2 * k + 4) + 1) := (pow_succ' _ _).symm
      _ = (n : ℝ) ^ (2 * n - 2 * k + 5) := by congr 1
  have hk2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (n : ℝ) * G.adjSpectralRadius ^ (2 * n - 2 * k + 4) :=
    mul_pos hn_pos (pow_pos hlam_pos _)
  exact (div_lt_div_of_pos_left hk2_pos hden_pos hden_lt).trans_le hge_lam

end ChromaticCorollaries

end Papers.arxiv_2604_24077

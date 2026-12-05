module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, Suraj Kumar Sahoo, "Sharp
   quadratic χ-binding functions for powers of bipartite graphs", arXiv:2608.27396,
   https://arxiv.org/abs/2608.27396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27396.ProbabilisticBound
public import Papers.arxiv_2608_27396.Subdivision
public import Papers.arxiv_2608_27396.UpperBound
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Power Lower Bound and Main Theorem (Theorem 5.2 and Theorem 1.1)

This module completes the formalization of Sadhukhan and Sahoo (`arXiv:2608.27396`):

1. **Theorem 5.2 (`thm:lower-higher`)**: for every fixed integer $r \ge 3$ and every sufficiently
   large prime power $q$, there exists a finite bipartite graph $G_{q, r}$ satisfying
   $\chi(G_{q, r}^r) \ge \frac{1}{832 \lfloor r/2 \rfloor^2} \omega(G_{q, r}^r)^2$ (using
   $\Gamma_q$ for $r = 3$ and the uniform $\lfloor r/2 \rfloor$-subdivision
   $S_{\lfloor r/2 \rfloor}(\Gamma_q)$ for $r \ge 4$).
2. **Remark after Theorem 4.3**: for all sufficiently large prime powers $q$, the square witness
   $\Gamma_q$ satisfies $\chi(\Gamma_q^2) \ge \frac{1}{208} \omega(\Gamma_q^2)^2$ and
   $\omega(\Gamma_q^2) \ge q + 2$.
3. **Pointwise $\chi$-binding function $f_r(t)$**: defined as the supremum of $\chi(G^r)$ over all
   finite bipartite graphs $G$ with $\omega(G^r) \le t$, proved universal across all finite types
   in arbitrary universes, monotone in $t$, bounded above by $2 t^2$ for $r \ge 2$ (and $t^2$ for
   even $r \ge 2$, and $2$ for $r = 1$).
4. **Theorem 1.1 (`thm:main`)**: for every fixed integer $r \ge 2$, $f_r(t) = \Theta_r(t^2)$
   (proved via Bertrand's postulate in both canonical `Asymptotics.IsTheta` form and explicit
   two-sided constant form).
-/

public section

namespace Papers.arxiv_2608_27396

open SimpleGraph Filter Asymptotics

/-! ### 1. Higher-power lower bound (Theorem 5.2 / `thm:lower-higher`) -/

section HigherPowers

/-- For $r = 3$, the cube of $\Gamma_q(\xi)$ agrees with $\Gamma_q(\xi)^2$ on both bipartition
classes $A_q$ and $B_q$, since distances within each part of a bipartite graph are even. -/
private theorem splitPG_cube_comap_inl {K : Type*} [Field K] (ξ : PGIncidence K → Bool) :
    ((splitPG K ξ).graphPower 3).comap Sum.inl = splitPGSquarePoint K ξ := by
  ext p₁ p₂
  change (((splitPG K ξ).graphPower 3).comap Sum.inl).Adj p₁ p₂ ↔
    (((splitPG K ξ).graphPower 2).comap Sum.inl).Adj p₁ p₂
  simp only [SimpleGraph.comap_adj, SimpleGraph.graphPower_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.trans (by norm_num)⟩
  exact isBipartiteWith_edist_le_two_mul_of_le_two_mul_add_one (splitPG_isBipartiteWith K ξ)
    (inl_mem_pointPart K p₁) (inl_mem_pointPart K p₂) (s := 1) h

private theorem splitPG_cube_comap_inr {K : Type*} [Field K] (ξ : PGIncidence K → Bool) :
    ((splitPG K ξ).graphPower 3).comap Sum.inr = splitPGSquareLine K ξ := by
  ext li₁ li₂
  change (((splitPG K ξ).graphPower 3).comap Sum.inr).Adj li₁ li₂ ↔
    (((splitPG K ξ).graphPower 2).comap Sum.inr).Adj li₁ li₂
  simp only [SimpleGraph.comap_adj, SimpleGraph.graphPower_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.trans (by norm_num)⟩
  exact isBipartiteWith_edist_le_two_mul_of_le_two_mul_add_one (splitPG_isBipartiteWith K ξ).symm
    (inr_mem_linePart K li₁) (inr_mem_linePart K li₂) (s := 1) h

/-- For $r = 3$, the clique number of $\Gamma_q(\xi)^3$ is at most $8q$ whenever
$\omega(\Gamma_q^2[A_q]) < 4q$ and $\omega(\Gamma_q^2[B_q]) < 4q$. -/
private theorem splitPG_cube_cliqueNum_le {K : Type*} [Field K] [Fintype K]
    (ξ : PGIncidence K → Bool)
    (hA : (splitPGSquarePoint K ξ).cliqueNum < 4 * Fintype.card K)
    (hB : (splitPGSquareLine K ξ).cliqueNum < 4 * Fintype.card K) :
    ((splitPG K ξ).graphPower 3).cliqueNum ≤ 8 * Fintype.card K := by
  classical
  obtain ⟨C, hC_clq, hC_card⟩ := ((splitPG K ξ).graphPower 3).exists_isNClique_cliqueNum
  rw [← hC_card]
  let CA : Finset (PGPoint K) := Finset.univ.filter (fun p ↦ Sum.inl p ∈ C)
  let CB : Finset (PGLine K × Bool) := Finset.univ.filter (fun li ↦ Sum.inr li ∈ C)
  have hsplit : C.card = CA.card + CB.card := by
    have hdisj : Disjoint (CA.map ⟨Sum.inl, Sum.inl_injective⟩)
        (CB.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hunion : C = CA.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        CB.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v
      cases v with
      | inl p => simp [CA, CB]
      | inr li => simp [CA, CB]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hCA_clq : (splitPGSquarePoint K ξ).IsClique (CA : Set (PGPoint K)) := by
    rw [← splitPG_cube_comap_inl]
    intro p₁ hp₁ p₂ hp₂ hne
    simp only [CA, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hC_clq hp₁ hp₂ (Sum.inl_injective.ne hne)
  have hCB_clq : (splitPGSquareLine K ξ).IsClique (CB : Set (PGLine K × Bool)) := by
    rw [← splitPG_cube_comap_inr]
    intro li₁ hli₁ li₂ hli₂ hne
    simp only [CB, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hli₁ hli₂
    exact hC_clq hli₁ hli₂ (Sum.inr_injective.ne hne)
  have hCA_le : CA.card ≤ 4 * Fintype.card K :=
    (hCA_clq.card_le_cliqueNum.trans hA.le)
  have hCB_le : CB.card ≤ 4 * Fintype.card K :=
    (hCB_clq.card_le_cliqueNum.trans hB.le)
  omega

/-- Companion prime-power existence theorem for all $r \ge 2$: for every sufficiently large prime
power $q$, there exists a finite bipartite graph $G$ with $\omega(G^r) \le 8 \lfloor r/2 \rfloor q$
and $\chi(G^r) \ge (q^2 + q + 1) / 13$. -/
theorem exists_bipartite_power_bounds_of_primePow {r : ℕ} (hr : 2 ≤ r) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → IsPrimePow q →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧
        (G.graphPower r).cliqueNum ≤ 8 * (r / 2) * q ∧
        ((q : ℝ) ^ 2 + q + 1) / 13 ≤ (((G.graphPower r).chromaticNumber).toNat : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := exists_splitPG_witness
  refine ⟨max q₀ 1, fun q hq hpp ↦ ?_⟩
  have hq1 : 1 ≤ q := (le_max_right _ _).trans hq
  obtain ⟨K, _, _, _, ξ, hcard, hα, hA, hB⟩ := hq₀ q ((le_max_left _ _).trans hq) hpp
  by_cases hr2 : r = 2
  · subst hr2
    refine ⟨SplitPGVert K, inferInstance, inferInstance, splitPG K ξ, inferInstance,
      splitPG_isBipartite K ξ, ?_, ?_⟩
    · have hω : ((splitPG K ξ).graphPower 2).cliqueNum ≤ 4 * q := by
        rw [← hcard] at hA hB ⊢
        exact splitPG_cliqueNum_le_of_part_cliqueNum_lt ξ hA hB
      omega
    · simpa [hcard] using splitPG_chromaticNumber_toNat_ge_of_indepNum_le ξ hα
  · by_cases hr3 : r = 3
    · subst hr3
      refine ⟨SplitPGVert K, inferInstance, inferInstance, splitPG K ξ, inferInstance,
        splitPG_isBipartite K ξ, ?_, ?_⟩
      · have hω : ((splitPG K ξ).graphPower 3).cliqueNum ≤ 8 * q := by
          rw [← hcard] at hA hB ⊢
          exact splitPG_cube_cliqueNum_le ξ hA hB
        simpa using hω
      · have hhom : splitPGSquarePoint K ξ →g (splitPG K ξ).graphPower 3 :=
          ⟨Sum.inl, fun h ↦ by
            rw [← splitPG_cube_comap_inl] at h
            exact h⟩
        have hmono : (splitPGSquarePoint K ξ).chromaticNumber ≤
            ((splitPG K ξ).graphPower 3).chromaticNumber :=
          SimpleGraph.chromaticNumber_mono_of_hom hhom
        have hcard_le : ((Fintype.card K ^ 2 + Fintype.card K + 1 : ℕ) : ℕ∞) ≤
            13 * ((splitPG K ξ).graphPower 3).chromaticNumber := by
          have h1 := card_le_indepNum_mul_chromaticNumber (splitPGSquarePoint K ξ)
          rw [card_pgPoint] at h1
          exact h1.trans (mul_le_mul' (Nat.cast_le.mpr hα) hmono)
        have hne : ((splitPG K ξ).graphPower 3).chromaticNumber ≠ ⊤ := by
          rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
          exact ⟨Fintype.card (SplitPGVert K), ((splitPG K ξ).graphPower 3).colorable_of_fintype⟩
        rw [← ENat.natCast_toNat hne, hcard] at hcard_le
        have hnat : q ^ 2 + q + 1 ≤ 13 * (((splitPG K ξ).graphPower 3).chromaticNumber).toNat := by
          exact_mod_cast hcard_le
        have hreal : (q : ℝ) ^ 2 + q + 1 ≤
            13 * ((((splitPG K ξ).graphPower 3).chromaticNumber).toNat : ℝ) := by
          exact_mod_cast hnat
        linarith
    · -- Case r ≥ 4: take L = r / 2 ≥ 2 and G = S_L(Γ_q)
      classical
      let L : ℕ := r / 2
      have hL : 2 ≤ L := by omega
      have hrmod : r = 2 * L ∨ r = 2 * L + 1 := by omega
      have htrans := subdivision_transfer (splitPG_isBipartite K ξ) (splitPG_c4Free K ξ) hL hrmod
      let G := uniformSubdivision (splitPG K ξ) L
      refine ⟨SubdivVert (splitPG K ξ) L, inferInstance, inferInstance, G, inferInstance,
        htrans.1, ?_, ?_⟩
      · have hω2 : ((splitPG K ξ).graphPower 2).cliqueNum ≤ 4 * q := by
          rw [← hcard] at hA hB ⊢
          exact splitPG_cliqueNum_le_of_part_cliqueNum_lt ξ hA hB
        have hΔ : (splitPG K ξ).maxDegree ≤ q + 1 := by
          simpa [hcard] using splitPG_maxDegree_le ξ
        have hωr : (G.graphPower r).cliqueNum ≤
            ((splitPG K ξ).graphPower 2).cliqueNum + 4 * (L - 1) * (splitPG K ξ).maxDegree :=
          htrans.2.2
        have hstep1 : 4 * (L - 1) * (splitPG K ξ).maxDegree ≤ 4 * (L - 1) * (q + 1) :=
          Nat.mul_le_mul_left _ hΔ
        have hstep2 : 4 * q + 4 * (L - 1) * (q + 1) ≤ 8 * L * q := by
          have hL1 : (L - 1) + 1 = L := by omega
          have hmul : 4 * q + 4 * (L - 1) * (q + 1) ≤ 4 * L * (q + 1) := by
            nlinarith
          have hq2 : q + 1 ≤ 2 * q := by omega
          calc
            4 * q + 4 * (L - 1) * (q + 1) ≤ 4 * L * (q + 1) := hmul
            _ ≤ 4 * L * (2 * q) := Nat.mul_le_mul_left _ hq2
            _ = 8 * L * q := by ring
        exact hωr.trans ((Nat.add_le_add hω2 hstep1).trans hstep2)
      · have hhom : (splitPG K ξ).graphPower 2 →g G.graphPower r :=
          ⟨Sum.inl, fun h ↦ by
            rw [← htrans.2.1] at h
            exact h⟩
        have hmono : ((splitPG K ξ).graphPower 2).chromaticNumber ≤
            (G.graphPower r).chromaticNumber :=
          SimpleGraph.chromaticNumber_mono_of_hom hhom
        have hne2 : ((splitPG K ξ).graphPower 2).chromaticNumber ≠ ⊤ := by
          rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
          exact ⟨Fintype.card (SplitPGVert K), ((splitPG K ξ).graphPower 2).colorable_of_fintype⟩
        have hneG : (G.graphPower r).chromaticNumber ≠ ⊤ := by
          rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
          exact ⟨Fintype.card (SubdivVert (splitPG K ξ) L), (G.graphPower r).colorable_of_fintype⟩
        have htoNat : (((splitPG K ξ).graphPower 2).chromaticNumber).toNat ≤
            ((G.graphPower r).chromaticNumber).toNat := by
          rw [← ENat.natCast_toNat hne2, ← ENat.natCast_toNat hneG] at hmono
          exact_mod_cast hmono
        have hchi2 : ((q : ℝ) ^ 2 + q + 1) / 13 ≤
            ((((splitPG K ξ).graphPower 2).chromaticNumber).toNat : ℝ) := by
          simpa [hcard] using splitPG_chromaticNumber_toNat_ge_of_indepNum_le ξ hα
        exact hchi2.trans (by exact_mod_cast htoNat)

/-- For every fixed integer $r \ge 3$ and every sufficiently large prime power $q$, there exists a
finite bipartite graph $G_{q, r}$ satisfying
$\chi(G_{q, r}^r) \ge \frac{1}{832 \lfloor r/2 \rfloor^2} \omega(G_{q, r}^r)^2$. -/
theorem exists_bipartite_higher_power_lower_bound {r : ℕ} (hr : 3 ≤ r) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → IsPrimePow q →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧
        (1 / (832 * ((r / 2 : ℕ) : ℝ) ^ 2)) * (((G.graphPower r).cliqueNum : ℝ) ^ 2) ≤
          (((G.graphPower r).chromaticNumber).toNat : ℝ) := by
  obtain ⟨q₀, hq₀⟩ := exists_bipartite_power_bounds_of_primePow (r := r) (by omega)
  refine ⟨q₀, fun q hq hpp ↦ ?_⟩
  obtain ⟨V, hFin, hDec, G, hAdj, hBip, hω, hχ⟩ := hq₀ q hq hpp
  refine ⟨V, hFin, hDec, G, hAdj, hBip, ?_⟩
  have hL_pos : (0 : ℝ) < ((r / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hωR : ((G.graphPower r).cliqueNum : ℝ) ≤ 8 * ((r / 2 : ℕ) : ℝ) * (q : ℝ) := by
    exact_mod_cast hω
  have hω_sq : ((G.graphPower r).cliqueNum : ℝ) ^ 2 ≤
      64 * ((r / 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    calc
      ((G.graphPower r).cliqueNum : ℝ) ^ 2
          ≤ (8 * ((r / 2 : ℕ) : ℝ) * (q : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hωR 2
      _ = 64 * ((r / 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  have hden_pos : (0 : ℝ) < 832 * ((r / 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hstep :
      (1 / (832 * ((r / 2 : ℕ) : ℝ) ^ 2)) * (((G.graphPower r).cliqueNum : ℝ) ^ 2) ≤
        (q : ℝ) ^ 2 / 13 := by
    rw [one_div, inv_mul_le_iff₀ hden_pos]
    calc
      ((G.graphPower r).cliqueNum : ℝ) ^ 2
          ≤ 64 * ((r / 2 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 := hω_sq
      _ = 832 * ((r / 2 : ℕ) : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 13) := by ring
  have hq2_le : (q : ℝ) ^ 2 / 13 ≤ ((q : ℝ) ^ 2 + q + 1) / 13 := by
    have : (0 : ℝ) ≤ (q : ℝ) := by positivity
    linarith
  exact (hstep.trans hq2_le).trans hχ

/-- For all sufficiently large prime powers $q$, there exists a finite bipartite $C_4$-free graph
$G$ satisfying $\chi(G^2) \ge \frac{1}{208} \omega(G^2)^2$ and $\omega(G^2) \ge q + 2$. -/
theorem exists_bipartite_square_ratio_lower_bound :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → IsPrimePow q →
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧
        (SimpleGraph.cycleGraph 4).Free G ∧
        (1 / 208 : ℝ) * (((G.graphPower 2).cliqueNum : ℝ) ^ 2) ≤
          (((G.graphPower 2).chromaticNumber).toNat : ℝ) ∧
        q + 2 ≤ (G.graphPower 2).cliqueNum := by
  obtain ⟨q₀, hq₀⟩ := exists_splitPG_witness
  refine ⟨q₀, fun q hq hpp ↦ ?_⟩
  obtain ⟨K, _, _, _, ξ, hcard, hα, hA, hB⟩ := hq₀ q hq hpp
  refine ⟨SplitPGVert K, inferInstance, inferInstance, splitPG K ξ, inferInstance,
    splitPG_isBipartite K ξ, splitPG_c4Free K ξ, ?_, ?_⟩
  · have hω : ((splitPG K ξ).graphPower 2).cliqueNum ≤ 4 * q := by
      rw [← hcard] at hA hB ⊢
      exact splitPG_cliqueNum_le_of_part_cliqueNum_lt ξ hA hB
    have hχ : ((q : ℝ) ^ 2 + q + 1) / 13 ≤
        ((((splitPG K ξ).graphPower 2).chromaticNumber).toNat : ℝ) := by
      simpa [hcard] using splitPG_chromaticNumber_toNat_ge_of_indepNum_le ξ hα
    have hωR : (((splitPG K ξ).graphPower 2).cliqueNum : ℝ) ≤ 4 * (q : ℝ) := by
      exact_mod_cast hω
    have hω_sq : (((splitPG K ξ).graphPower 2).cliqueNum : ℝ) ^ 2 ≤ 16 * (q : ℝ) ^ 2 := by
      calc
        (((splitPG K ξ).graphPower 2).cliqueNum : ℝ) ^ 2
            ≤ (4 * (q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hωR 2
        _ = 16 * (q : ℝ) ^ 2 := by ring
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
    linarith
  · simpa [hcard] using splitPG_cliqueNum_ge ξ

end HigherPowers

/-! ### 2. Pointwise $\chi$-binding function $f_r(t)$ and Main Theorem (Theorem 1.1) -/

section MainTheorem

/-- The pointwise $\chi$-binding function for $r$th powers of finite bipartite graphs:
$f_r(t) = \sup\{\chi(G^r) : G \text{ is finite bipartite and } \omega(G^r) \le t\}$.
Indexed over canonical vertex sets `Fin n` and proved universal over all finite vertex types
in `chromaticNumber_graphPower_le_chiBindingFun`. -/
noncomputable def chiBindingFun (r t : ℕ) : ℕ∞ :=
  ⨆ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : G.IsBipartite)
    (_ : (G.graphPower r).cliqueNum ≤ t), (G.graphPower r).chromaticNumber

/-- Universality across all finite types in arbitrary universes: for every finite bipartite graph
$G$ on `V : Type*` with $\omega(G^r) \le t$, we have $\chi(G^r) \le f_r(t)$. -/
theorem chromaticNumber_graphPower_le_chiBindingFun {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) {r t : ℕ} (hω : (G.graphPower r).cliqueNum ≤ t) :
    (G.graphPower r).chromaticNumber ≤ chiBindingFun r t := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G'] }
  have hBip' : G'.IsBipartite := by
    rw [SimpleGraph.IsBipartite] at hG ⊢
    exact hG.of_hom hiso.symm.toHom
  have hiso_pow : G.graphPower r ≃g G'.graphPower r := hiso.graphPower r
  have hω' : (G'.graphPower r).cliqueNum ≤ t := by
    rwa [← SimpleGraph.cliqueNum_eq_of_iso hiso_pow]
  have hχ_eq : (G.graphPower r).chromaticNumber = (G'.graphPower r).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom hiso_pow.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom hiso_pow.symm.toHom)
  rw [hχ_eq, chiBindingFun]
  exact le_iSup_of_le (Nat.card V) (le_iSup_of_le G'
    (le_iSup_of_le hBip' (le_iSup_of_le hω' le_rfl)))

/-- $f_r(t)$ is monotone non-decreasing in $t$. -/
theorem chiBindingFun_mono (r : ℕ) : Monotone (chiBindingFun r) := by
  intro t₁ t₂ ht
  refine iSup_le fun n ↦ iSup_le fun G ↦ iSup_le fun hBip ↦ iSup_le fun hω ↦ ?_
  exact chromaticNumber_graphPower_le_chiBindingFun hBip (hω.trans ht)

/-- Quadratic upper bound $f_r(t) \le 2 t^2$ for all $r, t \in \mathbb{N}$. -/
theorem chiBindingFun_le_two_mul_sq (r t : ℕ) :
    chiBindingFun r t ≤ ((2 * t ^ 2 : ℕ) : ℕ∞) := by
  refine iSup_le fun n ↦ iSup_le fun G ↦ iSup_le fun hBip ↦ iSup_le fun hω ↦ ?_
  calc
    (G.graphPower r).chromaticNumber
        ≤ ((2 * (G.graphPower r).cliqueNum ^ 2 : ℕ) : ℕ∞) :=
          chromaticNumber_graphPower_le_two_mul_cliqueNum_sq hBip r
    _ ≤ ((2 * t ^ 2 : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hω 2)

/-- Sharper quadratic upper bound $f_{2s}(t) \le t^2$ for even powers $r = 2s$. -/
theorem chiBindingFun_even_le_sq (s t : ℕ) :
    chiBindingFun (2 * s) t ≤ ((t ^ 2 : ℕ) : ℕ∞) := by
  refine iSup_le fun n ↦ iSup_le fun G ↦ iSup_le fun _ ↦ iSup_le fun hω ↦ ?_
  calc
    (G.graphPower (2 * s)).chromaticNumber
        ≤ (((G.graphPower (2 * s)).cliqueNum ^ 2 : ℕ) : ℕ∞) :=
          chromaticNumber_graphPower_even_le G s
    _ ≤ ((t ^ 2 : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.pow_le_pow_left hω 2

/-- For all $r, t \in \mathbb{N}$, $f_r(t)$ is finite. -/
theorem chiBindingFun_ne_top (r t : ℕ) : chiBindingFun r t ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (chiBindingFun_le_two_mul_sq r t)

/-- The degenerate case $r = 1$: $f_1(t) \le 2$ for every $t \in \mathbb{N}$. -/
theorem chiBindingFun_one_le_two (t : ℕ) : chiBindingFun 1 t ≤ 2 := by
  refine iSup_le fun n ↦ iSup_le fun G ↦ iSup_le fun hBip ↦ iSup_le fun _ ↦ ?_
  exact chromaticNumber_graphPower_one_le_two hBip

/-- Non-vacuity witness: for every $r$ and every $t \ge 1$, $f_r(t) \ge 1$ (witnessed by the
$1$-vertex graph). -/
theorem one_le_chiBindingFun_of_pos (r : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (1 : ℕ∞) ≤ chiBindingFun r t := by
  have hBip : (⊥ : SimpleGraph (Fin 1)).IsBipartite := SimpleGraph.IsBipartite.bot (Fin 1)
  have hω : ((⊥ : SimpleGraph (Fin 1)).graphPower r).cliqueNum ≤ t := by
    rw [SimpleGraph.graphPower_bot]
    obtain ⟨C, hC_clq, hC_card⟩ := (⊥ : SimpleGraph (Fin 1)).exists_isNClique_cliqueNum
    have hle1 : C.card ≤ 1 := by
      have := Finset.card_le_univ C
      simpa using this
    omega
  have hχ : ((⊥ : SimpleGraph (Fin 1)).graphPower r).chromaticNumber = 1 := by
    rw [SimpleGraph.graphPower_bot, SimpleGraph.chromaticNumber_bot]
  rw [← hχ]
  exact chromaticNumber_graphPower_le_chiBindingFun hBip hω

/-- Quadratic lower bound for $f_r(t)$ via Bertrand's postulate: for every fixed $r \ge 2$, there
exist $c > 0$ and $t_0 \in \mathbb{N}$ such that $f_r(t) \ge c t^2$ for all $t \ge t_0$. -/
theorem chiBindingFun_lower_bound {r : ℕ} (hr : 2 ≤ r) :
    ∃ (c : ℝ) (t₀ : ℕ), 0 < c ∧
      ∀ t : ℕ, t₀ ≤ t → c * (t : ℝ) ^ 2 ≤ ((chiBindingFun r t).toNat : ℝ) := by
  let C : ℕ := 8 * (r / 2)
  have hC_pos : 0 < C := by
    dsimp only [C]
    omega
  obtain ⟨q₀, hq₀⟩ := exists_bipartite_power_bounds_of_primePow hr
  let c : ℝ := 1 / (52 * (C : ℝ) ^ 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, 2 * C * max q₀ 1, hc_pos, fun t ht ↦ ?_⟩
  let m : ℕ := t / (2 * C)
  have hm_ge : max q₀ 1 ≤ m := by
    dsimp only [m]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * C)).mpr (by linarith)
  have hm_ne : m ≠ 0 := by
    have : 1 ≤ m := (le_max_right _ _).trans hm_ge
    omega
  obtain ⟨q, hq_prime, hm_lt_q, hq_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  have hq_ge : q₀ ≤ q := ((le_max_left _ _).trans hm_ge).trans hm_lt_q.le
  obtain ⟨V, hFin, hDec, G, hAdj, hBip, hω, hχ⟩ := hq₀ q hq_ge hq_prime.isPrimePow
  have hω_le_t : (G.graphPower r).cliqueNum ≤ t := by
    have hCq_le : C * q ≤ t := by
      calc
        C * q ≤ C * (2 * m) := Nat.mul_le_mul_left C hq_le_2m
        _ = 2 * C * (t / (2 * C)) := by ring
        _ ≤ t := Nat.mul_div_le t (2 * C)
    exact hω.trans hCq_le
  have hχ_le_f : (G.graphPower r).chromaticNumber ≤ chiBindingFun r t :=
    chromaticNumber_graphPower_le_chiBindingFun hBip hω_le_t
  have hneG : (G.graphPower r).chromaticNumber ≠ ⊤ := by
    rw [SimpleGraph.chromaticNumber_ne_top_iff_exists]
    exact ⟨Fintype.card V, (G.graphPower r).colorable_of_fintype⟩
  have hneF : chiBindingFun r t ≠ ⊤ := chiBindingFun_ne_top r t
  have htoNat : (((G.graphPower r).chromaticNumber).toNat : ℝ) ≤
      ((chiBindingFun r t).toNat : ℝ) := by
    rw [← ENat.natCast_toNat hneG, ← ENat.natCast_toNat hneF] at hχ_le_f
    exact_mod_cast (Nat.cast_le.mp hχ_le_f)
  have ht_lt : (t : ℝ) < 2 * (C : ℝ) * (q : ℝ) := by
    have hnat : t < 2 * C * q := by
      have h1 : t < 2 * C * (m + 1) := by
        dsimp only [m]
        have := Nat.lt_mul_div_succ t (by omega : 0 < 2 * C)
        linarith
      exact h1.trans_le (Nat.mul_le_mul_left (2 * C) hm_lt_q)
    exact_mod_cast hnat
  have ht_sq : (t : ℝ) ^ 2 ≤ 4 * (C : ℝ) ^ 2 * (q : ℝ) ^ 2 := by
    calc
      (t : ℝ) ^ 2 ≤ (2 * (C : ℝ) * (q : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht_lt.le 2
      _ = 4 * (C : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
  have hstep1 : c * (t : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 / 13 := by
    dsimp only [c]
    have hden : (0 : ℝ) < 52 * (C : ℝ) ^ 2 := by positivity
    rw [one_div, inv_mul_le_iff₀ hden]
    calc
      (t : ℝ) ^ 2 ≤ 4 * (C : ℝ) ^ 2 * (q : ℝ) ^ 2 := ht_sq
      _ = 52 * (C : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 13) := by ring
  have hstep2 : (q : ℝ) ^ 2 / 13 ≤ ((q : ℝ) ^ 2 + q + 1) / 13 := by
    have : (0 : ℝ) ≤ (q : ℝ) := by positivity
    linarith
  exact ((hstep1.trans hstep2).trans hχ).trans htoNat

/-- Explicit two-sided quadratic growth bounds for $f_r(t)$: for every fixed integer $r \ge 2$,
there exist constants $c_1, c_2 > 0$ and $t_0 \in \mathbb{N}$ such that
$c_1 t^2 \le f_r(t) \le c_2 t^2$ for all $t \ge t_0$. -/
theorem chiBindingFun_theta_bounds {r : ℕ} (hr : 2 ≤ r) :
    ∃ (c₁ c₂ : ℝ) (t₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ t : ℕ, t₀ ≤ t →
        c₁ * (t : ℝ) ^ 2 ≤ ((chiBindingFun r t).toNat : ℝ) ∧
        ((chiBindingFun r t).toNat : ℝ) ≤ c₂ * (t : ℝ) ^ 2 := by
  obtain ⟨c₁, t₀, hc₁, hlow⟩ := chiBindingFun_lower_bound hr
  refine ⟨c₁, 2, t₀, hc₁, by norm_num, fun t ht ↦ ⟨hlow t ht, ?_⟩⟩
  have hup := chiBindingFun_le_two_mul_sq r t
  rw [← ENat.natCast_toNat (chiBindingFun_ne_top r t)] at hup
  have hnat : (chiBindingFun r t).toNat ≤ 2 * t ^ 2 := Nat.cast_le.mp hup
  exact_mod_cast hnat

/-- Canonical `Asymptotics.IsTheta` quadratic growth bound: for every fixed integer $r \ge 2$,
$f_r(t) = \Theta_r(t^2)$ as $t \to \infty$. -/
theorem chiBindingFun_isTheta_sq {r : ℕ} (hr : 2 ≤ r) :
    (fun t : ℕ ↦ ((chiBindingFun r t).toNat : ℝ)) =Θ[atTop] (fun t : ℕ ↦ (t : ℝ) ^ 2) := by
  obtain ⟨c₁, c₂, t₀, hc₁, hc₂, hbounds⟩ := chiBindingFun_theta_bounds hr
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₂, ?_⟩
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact (hbounds t ht).2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨c₁⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [le_inv_mul_iff₀ hc₁]
    exact (hbounds t ht).1

end MainTheorem

end Papers.arxiv_2608_27396

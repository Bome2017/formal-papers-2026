module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import Papers.arxiv_2601_17726.NeighborhoodClaims

/-!
# Emptiness of $B$ and Extremal Graph Isomorphism

Formalizes Claims `\label{clm-11}` and `\label{clm-12}` and the final structural synthesis of
Section 3 of Wei, Lou, and He (`arXiv:2601.17726v1`) inside
`Papers.arxiv_2601_17726`:

1. **Claim 11 (`claim_11_B2_empty`)**: in a $Q$-maximal graph `G` with
   `max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m` and `m - k + 1 / m ^ 2 < q(G)`, the subset
   `B₂ = {w ∈ B | d_B(w) > 0}` is empty.
2. **Claim 12 (`claim_12_B_empty`)**: the full non-neighbor set `B = V \ N[uStar]` is empty.
3. **Section 3 synthesis (`IsQMaximal.nonempty_iso_starPlusMatching`)**: every such $Q$-maximal
   graph `G` is isomorphic to `starPlusMatching m k` ($S^+_{m, k+1}$).

## Main declarations

- `Papers.arxiv_2601_17726.claim_11_B2_empty`
- `Papers.arxiv_2601_17726.claim_12_B_empty`
- `Papers.arxiv_2601_17726.IsQMaximal.nonempty_iso_starPlusMatching`

## Source correspondence

Corresponds to Section 3 of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`): `\label{clm-11}`, and the final isomorphism synthesis
(lines 611–621).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Matrix

/-! ### 1. Claims 11 and 12 (Emptiness of $B_2$ and $B$) and Structural Isomorphism -/

section EmptinessOfB

private lemma q_pos_bounds {m k : ℕ} {q : ℝ} (hm : 7 * k + 31 ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q) :
    (m : ℝ) - (k : ℝ) < q ∧ 0 < q - (k : ℝ) - 2 ∧ 0 < q - 1 := by
  have hmR : 7 * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpos_inv : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma spectral_jump_bound {m k : ℕ} {q : ℝ}
    (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m) (hq : (m : ℝ) - (k : ℝ) < q) :
    0 < q - (k : ℝ) - 2 ∧ 0 < q - 1 ∧
      (q - (k : ℝ) - 2 + ((k : ℝ) + 1) * ((k : ℝ) + 3)) / (q - (k : ℝ) - 2) ^ 2 <
        2 / (q - 1) := by
  have hm2R : (k : ℝ) ^ 2 + 8 * ((k : ℝ) + 1) ≤ (m : ℝ) := by
    exact_mod_cast le_of_max_le_right hm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let t : ℝ := q - (k : ℝ) - 2; let s : ℝ := t - ((k : ℝ) ^ 2 + 6 * (k : ℝ) + 6)
  have hs_pos : 0 < s := by dsimp [s, t]; linarith
  have ht_pos : 0 < t := by dsimp [s] at hs_pos; nlinarith
  have hq1_eq : q - 1 = t + (k : ℝ) + 1 := by dsimp [t]; ring
  have hq1_pos : 0 < q - 1 := by linarith
  refine ⟨ht_pos, hq1_pos, ?_⟩
  rw [div_lt_div_iff₀ (sq_pos_of_pos ht_pos) hq1_pos, hq1_eq]
  have hid : 2 * t ^ 2 - (t + ((k : ℝ) + 1) * ((k : ℝ) + 3)) * (t + (k : ℝ) + 1) =
      s ^ 2 + ((k : ℝ) ^ 2 + 7 * (k : ℝ) + 8) * s + (3 * (k : ℝ) ^ 2 + 11 * (k : ℝ) + 9) := by
    dsimp [s]; ring
  have hpos_rhs : 0 < s ^ 2 + ((k : ℝ) ^ 2 + 7 * (k : ℝ) + 8) * s +
      (3 * (k : ℝ) ^ 2 + 11 * (k : ℝ) + 9) := by positivity
  linarith

private lemma walk_mem_B_of_eAB_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {uStar : V}
    (heAB : ∑ w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
      (G.neighborFinset w ∩ G.neighborFinset uStar).card = 0) :
    ∀ {a b : V}, G.Walk a b →
      a ∈ Finset.univ \ insert uStar (G.neighborFinset uStar) →
      b ∈ Finset.univ \ insert uStar (G.neighborFinset uStar)
  | _, _, .nil, ha => ha
  | a, _, .cons (v := y) hay p, ha => by
      have hdA_zero := (Finset.sum_eq_zero_iff.mp heAB) a ha
      have hy_not_A : y ∉ G.neighborFinset uStar := fun hyA ↦ Finset.card_ne_zero_of_mem
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, hyA⟩) hdA_zero
      have hy_ne_uStar : y ≠ uStar := fun hy_eq ↦ by
        rw [hy_eq] at hay
        exact (Finset.mem_sdiff.mp ha).2
          (Finset.mem_insert_of_mem ((G.mem_neighborFinset uStar a).mpr hay.symm))
      exact walk_mem_B_of_eAB_eq_zero heAB p <| Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h ↦
        (Finset.mem_insert.mp h).elim hy_ne_uStar hy_not_A⟩

private lemma card_inter_B_le_k_of_mem_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {uStar w : V}
    (hconn : G.Connected) (hm_edges : G.edgeFinset.card = m)
    (hA : (G.neighborFinset uStar).card = m - k - 1) (hm : k + 1 ≤ m)
    (hw : w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar)) :
    (G.neighborFinset w ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card ≤ k := by
  have hpart := two_mul_card_edgeFinset_eq_partition G uStar; rw [hm_edges, hA] at hpart
  have heAB_pos : 1 ≤ ∑ u ∈ G.neighborFinset uStar,
      (G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card := by
    have hcomm : ∑ u ∈ G.neighborFinset uStar,
        (G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card =
        ∑ z ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
          (G.neighborFinset z ∩ G.neighborFinset uStar).card := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
        sum_inter_neighborFinset_comm G (G.neighborFinset uStar)
          (Finset.univ \ insert uStar (G.neighborFinset uStar)) (fun _ _ ↦ (1 : ℕ))
    rw [hcomm]; by_contra h0; obtain ⟨p⟩ := hconn w uStar
    exact (Finset.mem_sdiff.mp (walk_mem_B_of_eAB_eq_zero (by omega) p hw)).2
      (Finset.mem_insert_self _ _)
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  let NB := G.neighborFinset w ∩ B
  have hw_not_NB : w ∉ NB := fun h ↦ G.notMem_neighborFinset_self w (Finset.mem_inter.mp h).1
  have hins_sub : insert w NB ⊆ B := Finset.insert_subset hw Finset.inter_subset_right
  have htwo_le : 2 * NB.card ≤ ∑ z ∈ B, (G.neighborFinset z ∩ B).card := by
    calc 2 * NB.card = (G.neighborFinset w ∩ B).card + ∑ _z ∈ NB, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, two_mul]
      _ ≤ (G.neighborFinset w ∩ B).card + ∑ z ∈ NB, (G.neighborFinset z ∩ B).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun z hz ↦ Finset.card_pos.mpr ⟨w,
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr
                ((G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1).symm, hw⟩⟩) _
      _ = ∑ z ∈ insert w NB, (G.neighborFinset z ∩ B).card :=
            (Finset.sum_insert (f := fun z ↦ (G.neighborFinset z ∩ B).card) hw_not_NB).symm
      _ ≤ ∑ z ∈ B, (G.neighborFinset z ∩ B).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hins_sub fun _ _ _ ↦ Nat.zero_le _
  change NB.card ≤ k
  change 2 * NB.card ≤ ∑ z ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
      (G.neighborFinset z ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card at htwo_le
  omega

private lemma weight_le_of_mem_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {q : ℝ} {uStar w : V}
    (hconn : G.Connected) (hm_edges : G.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free G)
    (hm : 7 * k + 31 ≤ m) (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q)
    (hx_pos : ∀ v, 0 < x v) (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x)
    (huStar : ∀ v, x v ≤ x uStar) (hA : (G.neighborFinset uStar).card = m - k - 1)
    (hw : w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar)) :
    x w ≤ (((k : ℝ) + 1) * ((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2) ^ 2)) * x uStar := by
  have hw_ne : w ≠ uStar := by
    rintro rfl; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_self _ _)
  have hdA := (claim_6_adj_A_and_eigenvector hm_edges hC4 hm hq hx_pos heig huStar hw_ne).1
  have hdB := card_inter_B_le_k_of_mem_B hconn hm_edges hA (by omega) hw
  have hdeg_eq := degree_eq_of_mem_B G hw
  have hdegR : (G.degree w : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast (show G.degree w ≤ k + 1 by omega)
  obtain ⟨_, hqk2_pos, _⟩ := q_pos_bounds hm hq; have hxuStar_pos := hx_pos uStar
  let M : ℝ := (((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2))) * x uStar
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hsum_le : ∑ v ∈ G.neighborFinset w, x v ≤ ((k : ℝ) + 1) * M := by
    calc ∑ v ∈ G.neighborFinset w, x v
        ≤ ∑ _v ∈ G.neighborFinset w, M := Finset.sum_le_sum fun v hv ↦ by
          have hv_ne : v ≠ uStar := fun hv_eq ↦ by
            rw [hv_eq] at hv
            exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem
              ((G.mem_neighborFinset uStar w).mpr ((G.mem_neighborFinset w uStar).mp hv).symm))
          exact (claim_10_degree_and_weight_bound hm_edges hC4 hm hq hx_pos heig huStar hA hv_ne).2
      _ = (G.degree w : ℝ) * M := by
          rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * M := mul_le_mul_of_nonneg_right hdegR hM_nn
  have hmul : (q - (k : ℝ) - 2) * x w ≤ ((k : ℝ) + 1) * M :=
    ((mul_le_mul_of_nonneg_right (by linarith) (hx_pos w).le).trans_eq
      (signlessLap_eigenvalue_eq heig w)).trans hsum_le
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * (q - (k : ℝ) - 2) ^ 2 by positivity)]
  have hM_clear : ((k : ℝ) + 1) * M * (2 * (q - (k : ℝ) - 2)) =
      ((k : ℝ) + 1) * ((k : ℝ) + 3) * x uStar := by dsimp [M]; field_simp [hqk2_pos.ne']
  have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 2 * (q - (k : ℝ) - 2) by positivity)
  nlinarith

private lemma false_of_adj_and_weight_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {uStar a b : V}
    (hmax : IsQMaximal G m k) (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < G.signlessLapSpectralRadius)
    (hx_pos : ∀ v, 0 < x v) (hx_unit : x ⬝ᵥ x = 1)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (huStar : ∀ v, x v ≤ x uStar) (hab : G.Adj a b)
    (hsum_ab : x a + x b ≤
      ((G.signlessLapSpectralRadius - (k : ℝ) - 2 + ((k : ℝ) + 1) * ((k : ℝ) + 3)) /
        (G.signlessLapSpectralRadius - (k : ℝ) - 2) ^ 2) * x uStar) :
    False := by
  let q := G.signlessLapSpectralRadius
  obtain ⟨_, hm_edges, hC4, hstar, _⟩ := (isQMaximal_iff G m k).mp hmax
  have hm1 : 7 * k + 31 ≤ m := le_of_max_le_left hm
  have hA := claim_A_size hm_edges hC4 hstar hm1 hq hx_pos heig huStar
  have hpend := claim_8_pendant_count hm_edges hm1 hA
  let A₁ := (G.neighborFinset uStar).filter fun u ↦ G.degree u = 1
  obtain ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁₂_ne⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hpend)
  obtain ⟨hu₁A, hdu₁⟩ := Finset.mem_filter.mp hu₁_mem
  obtain ⟨hu₂A, hdu₂⟩ := Finset.mem_filter.mp hu₂_mem
  obtain ⟨hq_gt_mk, _, hq1_pos⟩ := q_pos_bounds hm1 hq
  obtain ⟨_, _, hjump⟩ := spectral_jump_bound hm hq_gt_mk
  have hq_ne1 : q ≠ 1 := by linarith
  have hxu₁ := claim_9_pendant_weight heig hq_ne1 hu₁A hdu₁
  have hxu₂ := claim_9_pendant_weight heig hq_ne1 hu₂A hdu₂
  have hNu : ∀ {z : V}, z ∈ G.neighborFinset uStar → G.degree z = 1 →
      G.neighborFinset z = {uStar} := fun {z} hzA hdz ↦ by
    have hz_mem := (G.mem_neighborFinset z uStar).mpr ((G.mem_neighborFinset uStar z).mp hzA).symm
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree z).trans hdz)
    exact Finset.mem_singleton.mp (hv ▸ hz_mem) ▸ hv
  have hNu₁ := hNu hu₁A hdu₁; have hNu₂ := hNu hu₂A hdu₂
  have hu₁₂_nadj : ¬ G.Adj u₁ u₂ := fun hadj ↦ by
    have hmem : u₂ ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ u₂).mpr hadj
    rw [hNu₁, Finset.mem_singleton] at hmem; exact G.notMem_neighborFinset_self uStar (hmem ▸ hu₂A)
  let G' := edgeSwap G a b u₁ u₂
  have hG'_C4 : (cycleGraph 4).Free G' := by
    refine free_cycleGraph_four_edgeSwap hC4 fun v₁ v₂ h1 h2 h3 ↦ ?_
    have hv₁ : v₁ = uStar := Finset.mem_singleton.mp (hNu₁ ▸ (G.mem_neighborFinset u₁ v₁).mpr h1)
    have hv₂ : v₂ = uStar :=
      Finset.mem_singleton.mp (hNu₂ ▸ (G.mem_neighborFinset u₂ v₂).mpr h3.symm)
    rw [hv₁, hv₂] at h2; exact G.loopless.irrefl uStar h2
  have hG'_le : G'.signlessLapSpectralRadius ≤ q :=
    hmax.signlessLapSpectralRadius_le_of_card_edgeFinset
      ((card_edgeFinset_edgeSwap hab hu₁₂_ne hu₁₂_nadj).trans hm_edges) hG'_C4
      (free_starGraph_edgeSwap (by omega) hstar (by omega) (by omega))
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_unit
  have hG_ray : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = q := by
    rw [heig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
  have hG'_ray : q + (x u₁ + x u₂) ^ 2 - (x a + x b) ^ 2 ≤ G'.signlessLapSpectralRadius := by
    refine G'.le_signlessLapSpectralRadius_of_dotProduct_mulVec hx_ne ?_
    rw [hx_unit, mul_one, dotProduct_signlessLapMatrix_edgeSwap hab hu₁₂_ne hu₁₂_nadj x, hG_ray]
  have hsum_u₁₂ : x u₁ + x u₂ = (2 / (q - 1)) * x uStar := by rw [hxu₁, hxu₂]; ring
  have hlt_sum : x a + x b < x u₁ + x u₂ := by
    rw [hsum_u₁₂]; exact hsum_ab.trans_lt (mul_lt_mul_of_pos_right hjump (hx_pos uStar))
  have hab_pos : 0 < x a + x b := add_pos (hx_pos a) (hx_pos b)
  nlinarith

/-- **Claim 11**: in a `$Q$-maximal` graph `G` with
`max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m` and `m - k + 1 / m^2 < q(G)`, the subset
`B₂ = {w ∈ B | d_B(w) > 0}` is empty. -/
theorem claim_11_B2_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {uStar : V}
    (hmax : IsQMaximal G m k) (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < G.signlessLapSpectralRadius)
    (hx_pos : ∀ v, 0 < x v) (hx_unit : x ⬝ᵥ x = 1)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (huStar : ∀ v, x v ≤ x uStar) :
    (Finset.univ \ insert uStar (G.neighborFinset uStar)).filter
      (fun w ↦ 0 < (G.neighborFinset w ∩
        (Finset.univ \ insert uStar (G.neighborFinset uStar))).card) = ∅ := by
  by_contra hne
  obtain ⟨w₁, hw₁_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hw₁B, hw₁_pos⟩ := Finset.mem_filter.mp hw₁_mem
  obtain ⟨w₂, hw₂_mem⟩ := Finset.card_pos.mp hw₁_pos
  obtain ⟨hw₁₂_nbr, hw₂B⟩ := Finset.mem_inter.mp hw₂_mem
  have hw₁₂ : G.Adj w₁ w₂ := (G.mem_neighborFinset w₁ w₂).mp hw₁₂_nbr
  have hm1 : 7 * k + 31 ≤ m := le_of_max_le_left hm
  have hconn := claim_1_connected hmax (by omega)
  obtain ⟨_, hm_edges, hC4, hstar, _⟩ := (isQMaximal_iff G m k).mp hmax
  have hA := claim_A_size hm_edges hC4 hstar hm1 hq hx_pos heig huStar
  have hxw₁ := weight_le_of_mem_B hconn hm_edges hC4 hm1 hq hx_pos heig huStar hA hw₁B
  have hxw₂ := weight_le_of_mem_B hconn hm_edges hC4 hm1 hq hx_pos heig huStar hA hw₂B
  let q := G.signlessLapSpectralRadius; obtain ⟨_, hqk2_pos, _⟩ := q_pos_bounds hm1 hq
  have hsum_le : x w₁ + x w₂ ≤
      ((q - (k : ℝ) - 2 + ((k : ℝ) + 1) * ((k : ℝ) + 3)) /
        (q - (k : ℝ) - 2) ^ 2) * x uStar := by
    have hhalf_sum :
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2) ^ 2)) * x uStar +
          (((k : ℝ) + 1) * ((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2) ^ 2)) * x uStar =
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / (q - (k : ℝ) - 2) ^ 2) * x uStar := by
      field_simp [hqk2_pos.ne']; ring
    have h1 : x w₁ + x w₂ ≤
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / (q - (k : ℝ) - 2) ^ 2) * x uStar := by
      linarith [add_le_add hxw₁ hxw₂]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) (hx_pos uStar).le)
  exact false_of_adj_and_weight_sum_le hmax hm hq hx_pos hx_unit heig huStar hw₁₂ hsum_le

/-- **Claim 12**: in a `$Q$-maximal` graph `G` with
`max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m` and `m - k + 1 / m^2 < q(G)`, the non-neighbor set
`B = Finset.univ \ insert uStar (G.neighborFinset uStar)` is empty. -/
theorem claim_12_B_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {uStar : V}
    (hmax : IsQMaximal G m k) (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < G.signlessLapSpectralRadius)
    (hx_pos : ∀ v, 0 < x v) (hx_unit : x ⬝ᵥ x = 1)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (huStar : ∀ v, x v ≤ x uStar) :
    Finset.univ \ insert uStar (G.neighborFinset uStar) = ∅ := by
  by_contra hne; obtain ⟨w, hwB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hm1 : 7 * k + 31 ≤ m := le_of_max_le_left hm
  have hconn := claim_1_connected hmax (by omega)
  obtain ⟨hiso, hm_edges, hC4, hstar, _⟩ := (isQMaximal_iff G m k).mp hmax
  have hA := claim_A_size hm_edges hC4 hstar hm1 hq hx_pos heig huStar
  have hB2_empty := claim_11_B2_empty hmax hm hq hx_pos hx_unit heig huStar
  obtain ⟨u, hwu⟩ := (G.degree_pos_iff_exists_adj w).mp (hiso.degree_pos w)
  have hu_not_B : u ∉ Finset.univ \ insert uStar (G.neighborFinset uStar) := fun huB ↦ by
    have hpos : 0 < (G.neighborFinset w ∩
        (Finset.univ \ insert uStar (G.neighborFinset uStar))).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hwu, huB⟩⟩
    have hmem : w ∈ (Finset.univ \ insert uStar (G.neighborFinset uStar)).filter
        (fun z ↦ 0 < (G.neighborFinset z ∩
          (Finset.univ \ insert uStar (G.neighborFinset uStar))).card) :=
      Finset.mem_filter.mpr ⟨hwB, hpos⟩
    rw [hB2_empty] at hmem; exact Finset.notMem_empty w hmem
  have hu_ne_uStar : u ≠ uStar := fun hu_eq ↦ by
    rw [hu_eq] at hwu
    exact (Finset.mem_sdiff.mp hwB).2
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset uStar w).mpr hwu.symm))
  have huA : u ∈ G.neighborFinset uStar := by
    have hmem : u ∈ insert uStar (G.neighborFinset uStar) := by
      by_contra hnot; exact hu_not_B (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
    exact (Finset.mem_insert.mp hmem).resolve_left hu_ne_uStar
  have hxw := weight_le_of_mem_B hconn hm_edges hC4 hm1 hq hx_pos heig huStar hA hwB
  have hdu_le :=
    (claim_10_degree_and_weight_bound hm_edges hC4 hm1 hq hx_pos heig huStar hA hu_ne_uStar).1
  have huStar_Nu : uStar ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u uStar).mpr ((G.mem_neighborFinset uStar u).mp huA).symm
  let q := G.signlessLapSpectralRadius; obtain ⟨_, hqk2_pos, _⟩ := q_pos_bounds hm1 hq
  let M : ℝ := (((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2))) * x uStar
  have hM_nn : 0 ≤ M := by dsimp [M]; exact mul_nonneg (by positivity) (hx_pos uStar).le
  have hsum_u : ∑ v ∈ G.neighborFinset u, x v ≤ x uStar + ((k : ℝ) + 1) * M := by
    rw [← Finset.add_sum_erase _ _ huStar_Nu]
    have hcard_le : (((G.neighborFinset u).erase uStar).card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (show ((G.neighborFinset u).erase uStar).card ≤ k + 1 by
        rw [Finset.card_erase_of_mem huStar_Nu, card_neighborFinset_eq_degree]; omega)
    have herase : ∑ v ∈ (G.neighborFinset u).erase uStar, x v ≤ ((k : ℝ) + 1) * M := by
      calc ∑ v ∈ (G.neighborFinset u).erase uStar, x v
          ≤ ∑ _v ∈ (G.neighborFinset u).erase uStar, M :=
            Finset.sum_le_sum fun v hv ↦
              (claim_10_degree_and_weight_bound hm_edges hC4 hm1 hq hx_pos heig huStar hA
                (Finset.mem_erase.mp hv).1).2
        _ = (((G.neighborFinset u).erase uStar).card : ℝ) * M := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℝ) + 1) * M := mul_le_mul_of_nonneg_right hcard_le hM_nn
    linarith
  have hduR : (G.degree u : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hdu_le
  have hmul_u : (q - (k : ℝ) - 2) * x u ≤ x uStar + ((k : ℝ) + 1) * M :=
    ((mul_le_mul_of_nonneg_right (by linarith) (hx_pos u).le).trans_eq
      (signlessLap_eigenvalue_eq heig u)).trans hsum_u
  have hxu : x u ≤
      ((2 * (q - (k : ℝ) - 2) + ((k : ℝ) + 1) * ((k : ℝ) + 3)) /
        (2 * (q - (k : ℝ) - 2) ^ 2)) * x uStar := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * (q - (k : ℝ) - 2) ^ 2 by positivity)]
    have hM_clear : (x uStar + ((k : ℝ) + 1) * M) * (2 * (q - (k : ℝ) - 2)) =
        (2 * (q - (k : ℝ) - 2) + ((k : ℝ) + 1) * ((k : ℝ) + 3)) * x uStar := by
      have hq_ne : q - (k : ℝ) - 2 ≠ 0 := hqk2_pos.ne'; dsimp [M]; field_simp [hq_ne]
    have hmul2 := mul_le_mul_of_nonneg_right hmul_u (show 0 ≤ 2 * (q - (k : ℝ) - 2) by positivity)
    nlinarith
  have hsum_wu : x w + x u ≤
      ((q - (k : ℝ) - 2 + ((k : ℝ) + 1) * ((k : ℝ) + 3)) /
        (q - (k : ℝ) - 2) ^ 2) * x uStar := by
    have hring :
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2) ^ 2)) * x uStar +
          ((2 * (q - (k : ℝ) - 2) + ((k : ℝ) + 1) * ((k : ℝ) + 3)) /
            (2 * (q - (k : ℝ) - 2) ^ 2)) * x uStar =
          ((q - (k : ℝ) - 2 + ((k : ℝ) + 1) * ((k : ℝ) + 3)) /
            (q - (k : ℝ) - 2) ^ 2) * x uStar := by field_simp [hqk2_pos.ne']; ring
    linarith [add_le_add hxw hxu]
  exact false_of_adj_and_weight_sum_le hmax hm hq hx_pos hx_unit heig huStar hwu hsum_wu

/-- Synthesis of Section 3: every `$Q$-maximal` graph `G` with
`max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m` and `m - k + 1 / m^2 < q(G)` is isomorphic to
`starPlusMatching m k` ($S^+_{m, k+1}$). -/
theorem IsQMaximal.nonempty_iso_starPlusMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ}
    (hmax : IsQMaximal G m k) (hm : max (7 * k + 31) (k ^ 2 + 8 * (k + 1)) ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < G.signlessLapSpectralRadius) :
    Nonempty (G ≃g starPlusMatching m k) := by
  classical
  have hm1 : 7 * k + 31 ≤ m := le_of_max_le_left hm
  have hconn := claim_1_connected hmax (by omega); have : Nonempty V := hconn.nonempty
  obtain ⟨x, hx_pos, hx_unit, heig⟩ := hconn.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  obtain ⟨uStar, _, huStar_mem⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have huStar : ∀ v : V, x v ≤ x uStar := fun v ↦ huStar_mem v (Finset.mem_univ v)
  obtain ⟨_, hm_edges, hC4, hstar, _⟩ := (isQMaximal_iff G m k).mp hmax
  have hA_card := claim_A_size hm_edges hC4 hstar hm1 hq hx_pos heig huStar
  have hB_empty := claim_12_B_empty hmax hm hq hx_pos hx_unit heig huStar
  have huniv : Finset.univ = insert uStar (G.neighborFinset uStar) :=
    Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hB_empty) (Finset.subset_univ _)
  have hdegA : ∀ u ∈ G.neighborFinset uStar,
      (G.neighborFinset u ∩ G.neighborFinset uStar).card ≤ 1 := fun u hu ↦
    (claim_6_adj_A_and_eigenvector hm_edges hC4 hm1 hq hx_pos heig huStar
      (by rintro rfl; exact G.notMem_neighborFinset_self u hu)).1
  let A : Finset V := G.neighborFinset uStar
  have h2eA_induce : 2 * (G.induce (A : Set V)).edgeFinset.card =
      ∑ u ∈ A, (G.neighborFinset u ∩ A).card := by
    rw [← (G.induce (A : Set V)).sum_degrees_eq_twice_card_edges]
    have hdeg_ind : ∀ u : (A : Set V),
        (G.induce (A : Set V)).degree u = (G.neighborFinset u.1 ∩ A).card := fun u ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hmap : ((G.induce (A : Set V)).neighborFinset u).map
          ⟨Subtype.val, Subtype.val_injective⟩ = G.neighborFinset u.1 ∩ A := by
        ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
          Finset.mem_inter, Subtype.exists, Finset.mem_coe]
        exact ⟨fun ⟨_, hwA, hadj, rfl⟩ ↦ ⟨hadj, hwA⟩, fun ⟨hadj, hwA⟩ ↦ ⟨w, hwA, hadj, rfl⟩⟩
      rw [← hmap, Finset.card_map]
    simp_rw [hdeg_ind]; exact Finset.sum_coe_sort A (fun u ↦ (G.neighborFinset u ∩ A).card)
  have hpart := two_mul_card_edgeFinset_eq_partition G uStar
  have heAB0 : ∑ u ∈ A, (G.neighborFinset u ∩ (Finset.univ \ insert uStar A)).card = 0 := by
    simp [A, hB_empty]
  have heB0 : ∑ w ∈ Finset.univ \ insert uStar A,
      (G.neighborFinset w ∩ (Finset.univ \ insert uStar A)).card = 0 := by
    simp [A, hB_empty]
  have h2eA_eq : ∑ u ∈ A, (G.neighborFinset u ∩ A).card = 2 * (k + 1) := by
    change 2 * G.edgeFinset.card = 2 * A.card + (∑ u ∈ A, (G.neighborFinset u ∩ A).card) +
      2 * (∑ u ∈ A, (G.neighborFinset u ∩ (Finset.univ \ insert uStar A)).card) +
      (∑ w ∈ Finset.univ \ insert uStar A,
        (G.neighborFinset w ∩ (Finset.univ \ insert uStar A)).card) at hpart
    rw [hm_edges, hA_card, heAB0, heB0] at hpart; omega
  have hedgeA : (G.induce (A : Set V)).edgeFinset.card = k + 1 := by omega
  exact iso_starPlusMatching_of_neighborSet_eq uStar (by omega) hA_card huniv hdegA hedgeA

end EmptinessOfB

end Papers.arxiv_2601_17726

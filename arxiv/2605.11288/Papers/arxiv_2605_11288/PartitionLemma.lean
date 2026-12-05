module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, António Girão,
   Bertille Granet, Gal Kronenberg, "On $2$-factors of Hamiltonian graphs", arXiv:2605.11288,
   https://arxiv.org/abs/2605.11288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2605_11288.Chernoff
import Papers.arxiv_2605_11288.Partition

/-!
# Common-Neighborhood Vertex Partition (Lemma 7)

Formalization of Lemma 7 (`lm:part`) of Alberto Espuny Díaz, António Girão, Bertille Granet, and
Gal Kronenberg, *"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), inside
`namespace Papers.arxiv_2605_11288` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), assembling `bipartite_equipartition_minDegree`, `claim_M_subset`, and
`claim_R_common_neighbors` from `Papers.arxiv_2605_11288.Partition` together with product
uniform Chernoff concentration from `Papers.arxiv_2605_11288.Chernoff`.

## Main declarations

- `Papers.arxiv_2605_11288.graph_common_neighbor_partition`: general $m$-set common-neighbor
  partition theorem (`lm:part`).
- `Papers.arxiv_2605_11288.graph_pair_common_neighbor_partition`: the $m = 2$ specialization for
  pairs of distinct vertices in the same part.
- `Papers.arxiv_2605_11288.graph_common_neighbor_partition_minDegree`: variant phrased directly
  in terms of `SimpleGraph.minDegree`.

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.1 (`sec:part`, `main.tex:726-826`), Lemma 7 (`lm:part`, `main.tex:732-736`, proof
    at `main.tex:738-826`, especially the random coloring argument at `main.tex:807-826`).
-/

public section

noncomputable section

open scoped Finset
open MeasureTheory ProbabilityTheory Set SimpleGraph

namespace Papers.arxiv_2605_11288

section AsymptoticHelpers

private lemma exists_nat_rpow_ge {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → M ≤ (n : ℝ) ^ α := by
  let k : ℕ := max 1 (Nat.ceil (1 / α))
  have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hkα : (1 : ℝ) ≤ (k : ℝ) * α := by
    have hceil : 1 / α ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / α)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / α)))
    exact (div_le_iff₀ hα).mp hceil
  let B : ℝ := max 1 M
  refine ⟨max 1 (Nat.ceil (B ^ k)), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hnB : B ^ k ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hpow : B ^ k ≤ ((n : ℝ) ^ α) ^ k := by
    refine hnB.trans ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul (by linarith)]
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simpa [mul_comm] using hkα)
  have hB : B ≤ (n : ℝ) ^ α :=
    le_of_pow_le_pow_left₀ hk0.ne' (Real.rpow_nonneg (by linarith) α) hpow
  exact (le_max_right 1 M).trans hB

private lemma exists_nat_mul_exp_neg_rpow_lt {c α C : ℝ} (hc : 0 < c) (hα : 0 < α) (hC : 0 < C) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) * Real.exp (-c * (n : ℝ) ^ α) < C := by
  let k : ℕ := max 1 (Nat.ceil (2 / α))
  have hk2 : (2 : ℝ) ≤ (k : ℝ) * α := by
    have hceil : 2 / α ≤ (k : ℝ) :=
      (Nat.le_ceil (2 / α)).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (2 / α)))
    exact (div_le_iff₀ hα).mp hceil
  let D : ℝ := (Nat.factorial k : ℝ) / c ^ k
  obtain ⟨n₀, hn₀1, hn₀⟩ := exists_nat_rpow_ge (show (0 : ℝ) < 1 by norm_num) (D / C + 1)
  refine ⟨n₀, hn₀1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₀1.trans hn
  have hDC : D / C + 1 ≤ (n : ℝ) := by simpa using hn₀ n hn
  have hy_nonneg : 0 ≤ c * (n : ℝ) ^ α := by positivity
  have hexp_ge : (c * (n : ℝ) ^ α) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp (c * (n : ℝ) ^ α) :=
    Real.pow_div_factorial_le_exp _ hy_nonneg k
  have hexp_neg : Real.exp (-c * (n : ℝ) ^ α) ≤
      (Nat.factorial k : ℝ) / (c * (n : ℝ) ^ α) ^ k := by
    rw [show -c * (n : ℝ) ^ α = -(c * (n : ℝ) ^ α) by ring, Real.exp_neg]
    have hyk_pos : 0 < (c * (n : ℝ) ^ α) ^ k := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hyk_pos, one_mul]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))] at hexp_ge
    simpa [mul_comm] using hexp_ge
  have hpow_ge : (n : ℝ) ^ (2 : ℝ) ≤ ((n : ℝ) ^ α) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simpa [mul_comm] using hk2)
  have hn2 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hden_ge : c ^ k * ((n : ℝ) * (n : ℝ)) ≤ (c * (n : ℝ) ^ α) ^ k := by
    rw [mul_pow, ← hn2]
    gcongr
  have hle : (n : ℝ) * Real.exp (-c * (n : ℝ) ^ α) ≤ D / (n : ℝ) := by
    calc
      (n : ℝ) * Real.exp (-c * (n : ℝ) ^ α) ≤
          (n : ℝ) * ((Nat.factorial k : ℝ) / (c * (n : ℝ) ^ α) ^ k) := by gcongr
      _ ≤ (n : ℝ) * ((Nat.factorial k : ℝ) / (c ^ k * ((n : ℝ) * (n : ℝ)))) := by
        gcongr
      _ = D / (n : ℝ) := by
        simp only [D]
        field_simp
  refine hle.trans_lt ?_
  rw [div_lt_iff₀ (by linarith)]
  have hlt : D / C < (n : ℝ) := by linarith
  rw [mul_comm C (n : ℝ)]
  exact (div_lt_iff₀ hC).mp hlt

end AsymptoticHelpers

section HalfPartition

private theorem half_partition (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2)
    (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε0 : 0 < ε)
    (hεζ₁ : 6 * ε ≤ ζ / 4)
    (hεζ₂ : 12 * ε * (Nat.ceil (2 * (m : ℝ) / ζ) : ℝ) ≤ ζ ^ 2) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V),
      n₀ ≤ Fintype.card V →
      Fintype.card V / 3 ≤ A.card →
      B.Nonempty →
      (∀ v ∈ B, (Fintype.card V : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ A).card : ℝ)) →
      (∀ u ∈ A, (Fintype.card V : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset u ∩ B).card : ℝ)) →
      ∃ (r : ℕ) (P : Fin r → Finset V),
        1 ≤ r ∧ (r : ℝ) ≤ (B.card : ℝ) / (Fintype.card V : ℝ) ^ (1 - ζ) ∧
        (∀ i : Fin r, (Fintype.card V : ℝ) ^ (1 - ζ) ≤ ((P i).card : ℝ)) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = B ∧
        ∀ i : Fin r, ∀ S ⊆ P i, S.card = m →
          (Fintype.card V : ℝ) ^ (1 - ζ) + 1 ≤ ((⋂ v ∈ S, G.neighborSet v).ncard : ℝ) := by
  let ℓ : ℕ := Nat.ceil (2 * (m : ℝ) / ζ)
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨n_M, hn_M⟩ := claim_M_subset ζ hζ0 hζ1 m hm ε hε0 hεζ₁
  obtain ⟨n_R, hn_R⟩ := claim_R_common_neighbors ζ hζ0 hζ1 m hm ε hε0 hεζ₂
  have hζ_gap : 0 < ζ - 2 * ζ ^ 2 := by nlinarith
  have h1_2ζ2 : 0 < 1 - 2 * ζ ^ 2 := by nlinarith
  obtain ⟨n₁, _, hn₁⟩ := exists_nat_rpow_ge hζ_gap 2
  obtain ⟨n₂, _, hn₂⟩ :=
    exists_nat_mul_exp_neg_rpow_lt (c := 1 / 8) (α := 1 - 2 * ζ ^ 2) (C := 1)
      (by norm_num) h1_2ζ2 (by norm_num)
  refine ⟨max 1 (max (max n_M n_R) (max n₁ n₂)), ?_⟩
  intro V _ _ G _ A B hn hAcard hB_ne hBdeg hAdeg
  let n : ℕ := Fintype.card V
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnn_M : n_M ≤ n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hn)
  have hnn_R : n_R ≤ n :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hn)
  have hnn₁ : n₁ ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hn)
  have hnn₂ : n₂ ≤ n :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hn)
  have h2_le_gap : (2 : ℝ) ≤ (n : ℝ) ^ (ζ - 2 * ζ ^ 2) := hn₁ n hnn₁
  have hexp_lt : (n : ℝ) * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * ζ ^ 2)) < 1 :=
    hn₂ n hnn₂
  obtain ⟨M, hMA, hM_card, hM_deg, hM_no_bad⟩ := hn_M G A B hnn_M hAcard hBdeg
  let goodCols (v : V) : Finset (Finset V) :=
    (M.powersetCard ℓ).filter fun L ↦
      (∀ x ∈ L, G.Adj v x) ∧
      (n : ℝ) ^ (1 - ζ ^ 2) ≤ ((B.filter fun u ↦ ∀ x ∈ L, G.Adj u x).card : ℝ)
  have hgood_ne : ∀ v : ↥B, (goodCols v.1).Nonempty := by
    rintro ⟨v, hvB⟩
    let T_v : Finset V := G.neighborFinset v ∩ M
    have hT_v_sub : T_v ⊆ A := Finset.inter_subset_right.trans hMA
    have hT_v_lb : (n : ℝ) ^ (3 * ε) ≤ (T_v.card : ℝ) := hM_deg v hvB
    have hT_v_deg : ∀ u ∈ T_v, (n : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset u ∩ B).card : ℝ) :=
      fun u hu ↦ hAdeg u (hT_v_sub hu)
    obtain ⟨R, hRB, hR_card, hR_common⟩ := hn_R G A B T_v hnn_R hT_v_sub hT_v_lb hT_v_deg
    change ℓ ≤ (T_v.filter fun u ↦ ∀ w ∈ R, G.Adj w u).card at hR_common
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hR_common
    refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hL_card⟩, ?_, ?_⟩⟩
    · exact hL_sub.trans ((Finset.filter_subset _ _).trans Finset.inter_subset_right)
    · intro x hxL
      have hxT : x ∈ T_v := Finset.filter_subset _ _ (hL_sub hxL)
      exact (G.mem_neighborFinset v x).mp (Finset.inter_subset_left hxT)
    · refine hR_card.trans ?_
      exact_mod_cast Finset.card_le_card fun w hwR ↦ Finset.mem_filter.mpr ⟨hRB hwR, fun x hxL ↦
        (Finset.mem_filter.mp (hL_sub hxL)).2 w hwR⟩
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (↥B → Finset V) :=
    Measure.pi fun v : ↥B ↦ uniformOn (goodCols v.1 : Set (Finset V))
  have hpi : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformPi (fun v : ↥B ↦ goodCols v.1) hgood_ne
  let activeColors : Finset (Finset V) :=
    (M.powersetCard ℓ).filter fun L ↦ ∃ v ∈ B, L ∈ goodCols v
  let badL (L : Finset V) : Set (↥B → Finset V) :=
    {ω : ↥B → Finset V |
      (((Finset.univ : Finset ↥B).filter fun v ↦ ω v = L).card : ℝ) < (n : ℝ) ^ (1 - ζ)}
  have hMℓ_ub : ((M.powersetCard ℓ).card : ℝ) ≤ (n : ℝ) ^ (6 * ε * ℓ) := by
    have hM_le : (M.card : ℝ) ≤ (n : ℝ) ^ (6 * ε) := by
      rw [hM_card]
      exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    calc
      ((M.powersetCard ℓ).card : ℝ) = (M.card.choose ℓ : ℝ) := by rw [Finset.card_powersetCard]
      _ ≤ ((M.card ^ ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_pow M.card ℓ
      _ = (M.card : ℝ) ^ ℓ := by push_cast; rfl
      _ ≤ ((n : ℝ) ^ (6 * ε)) ^ ℓ := by gcongr
      _ = (n : ℝ) ^ (6 * ε * ℓ) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (6 * ε)) ℓ, ← Real.rpow_mul hn_pos.le]
  have h6εℓ_le : 6 * ε * (ℓ : ℝ) ≤ ζ ^ 2 / 2 := by
    have h12 : 12 * ε * (ℓ : ℝ) ≤ ζ ^ 2 := hεζ₂
    linarith
  have hbadL_le : ∀ L ∈ activeColors,
      μ.real (badL L) ≤ Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * ζ ^ 2)) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    rcases hL with ⟨hL_mem, ⟨v₀, _, hLv₀⟩⟩
    have hL_lb : (n : ℝ) ^ (1 - ζ ^ 2) ≤ ((B.filter fun u ↦ ∀ x ∈ L, G.Adj u x).card : ℝ) :=
      (Finset.mem_filter.mp hLv₀).2.2
    let suppL : Finset ↥B := (Finset.univ : Finset ↥B).filter fun v ↦ L ∈ goodCols v.1
    have hsupp_map : suppL.map ⟨Subtype.val, Subtype.val_injective⟩ =
        B.filter fun u ↦ ∀ x ∈ L, G.Adj u x := by
      ext u
      simp only [suppL, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨huB, hLu⟩
        exact ⟨huB, (Finset.mem_filter.mp hLu).2.1⟩
      · rintro ⟨huB, hadj⟩
        exact ⟨huB, Finset.mem_filter.mpr ⟨hL_mem, hadj, hL_lb⟩⟩
    have hsupp_card : (n : ℝ) ^ (1 - ζ ^ 2) ≤ (suppL.card : ℝ) := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hsupp_map]
      exact hL_lb
    let μL : ℝ := ∑ v ∈ (Finset.univ : Finset ↥B),
      if L ∈ goodCols v.1 then ((goodCols v.1).card : ℝ)⁻¹ else 0
    have hμL_eq : μL = ∑ v ∈ suppL, ((goodCols v.1).card : ℝ)⁻¹ := by
      simp only [μL, suppL, Finset.sum_filter]
    have hinv_ge : ∀ v : ↥B, (n : ℝ) ^ (-(6 * ε * ℓ)) ≤ ((goodCols v.1).card : ℝ)⁻¹ := by
      intro v
      have hpos : (0 : ℝ) < ((goodCols v.1).card : ℝ) := by
        exact_mod_cast Finset.Nonempty.card_pos (hgood_ne v)
      have hle : ((goodCols v.1).card : ℝ) ≤ (n : ℝ) ^ (6 * ε * ℓ) := by
        have hsub_le : (goodCols v.1).card ≤ (M.powersetCard ℓ).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        exact (by exact_mod_cast hsub_le : ((goodCols v.1).card : ℝ) ≤ _).trans hMℓ_ub
      rw [Real.rpow_neg hn_pos.le]
      exact inv_anti₀ hpos hle
    have hμL_ge : (n : ℝ) ^ (1 - 2 * ζ ^ 2) ≤ μL := by
      calc
        (n : ℝ) ^ (1 - 2 * ζ ^ 2) ≤ (n : ℝ) ^ (1 - ζ ^ 2 - 6 * ε * (ℓ : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hn_ge_one ?_
              have hζ2_nn : 0 ≤ ζ ^ 2 := by positivity
              linarith
        _ = (n : ℝ) ^ (1 - ζ ^ 2) * (n : ℝ) ^ (-(6 * ε * (ℓ : ℝ))) := by
              rw [← Real.rpow_add hn_pos]
              congr 1
        _ ≤ (suppL.card : ℝ) * (n : ℝ) ^ (-(6 * ε * (ℓ : ℝ))) := by gcongr
        _ = ∑ _v ∈ suppL, (n : ℝ) ^ (-(6 * ε * (ℓ : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ suppL, ((goodCols v.1).card : ℝ)⁻¹ :=
              Finset.sum_le_sum fun v _ ↦ hinv_ge v
        _ = μL := hμL_eq.symm
    have hrpow_cmp : (n : ℝ) ^ (1 - ζ) ≤ (1 - 1 / 2 : ℝ) * μL := by
      have hprod : (n : ℝ) ^ (1 - ζ) * 2 ≤ (n : ℝ) ^ (1 - 2 * ζ ^ 2) := by
        calc
          (n : ℝ) ^ (1 - ζ) * 2
              ≤ (n : ℝ) ^ (1 - ζ) * (n : ℝ) ^ (ζ - 2 * ζ ^ 2) := by gcongr
          _ = (n : ℝ) ^ (1 - 2 * ζ ^ 2) := by
                rw [← Real.rpow_add hn_pos]
                congr 1
                ring
      linarith
    have hsub : badL L ⊆ {ω : ↥B → Finset V |
        (((Finset.univ : Finset ↥B).filter fun v ↦ ω v = L).card : ℝ) < (1 - 1 / 2 : ℝ) * μL} := by
      intro ω hω
      simp only [badL, Set.mem_ofPred_eq] at hω ⊢
      exact hω.trans_le hrpow_cmp
    have hcher := chernoff_uniformPi_indicator_lt (fun v : ↥B ↦ goodCols v.1) hgood_ne
      (Finset.univ : Finset ↥B) L (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hcher.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hbad_lt : μ.real (⋃ L ∈ activeColors, badL L) < 1 := by
    have hact_ub : (activeColors.card : ℝ) ≤ (n : ℝ) := by
      have hle_M : (activeColors.card : ℝ) ≤ ((M.powersetCard ℓ).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h6εℓ_le_one : 6 * ε * (ℓ : ℝ) ≤ 1 := by nlinarith
      calc
        (activeColors.card : ℝ) ≤ ((M.powersetCard ℓ).card : ℝ) := hle_M
        _ ≤ (n : ℝ) ^ (6 * ε * (ℓ : ℝ)) := hMℓ_ub
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge_one h6εℓ_le_one
        _ = (n : ℝ) := Real.rpow_one _
    calc
      μ.real (⋃ L ∈ activeColors, badL L)
          ≤ ∑ L ∈ activeColors, μ.real (badL L) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _L ∈ activeColors, Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * ζ ^ 2)) :=
            Finset.sum_le_sum fun L hL ↦ hbadL_le L hL
      _ = (activeColors.card : ℝ) * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * ζ ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - 2 * ζ ^ 2)) := by gcongr
      _ < 1 := hexp_lt
  obtain ⟨ω, hω_mem, hω_good⟩ :=
    exists_mem_of_measureReal_lt_one_uniformPi (fun v : ↥B ↦ goodCols v.1) hgood_ne hbad_lt
  let usedColors : Finset (Finset V) := (Finset.univ : Finset ↥B).image ω
  have hused_ne : usedColors.Nonempty := by
    rcases hB_ne with ⟨v₀, hv₀⟩
    exact ⟨ω ⟨v₀, hv₀⟩, Finset.mem_image_of_mem ω (Finset.mem_univ _)⟩
  let r : ℕ := usedColors.card
  let colorOf : Fin r → Finset V := fun i ↦ (usedColors.equivFin.symm i).1
  let P : Fin r → Finset V := fun i ↦
    ((Finset.univ : Finset ↥B).filter fun v ↦ ω v = colorOf i).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hr_pos : 1 ≤ r := Finset.Nonempty.card_pos hused_ne
  have hPi_size : ∀ i : Fin r, (n : ℝ) ^ (1 - ζ) ≤ ((P i).card : ℝ) := by
    intro i
    have hcol_used : colorOf i ∈ usedColors := (usedColors.equivFin.symm i).2
    rcases Finset.mem_image.mp hcol_used with ⟨v₀, _, hv₀⟩
    have hv₀_good : colorOf i ∈ goodCols v₀.1 := by
      rw [← hv₀]
      exact hω_mem v₀
    have hcol_active : colorOf i ∈ activeColors := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hv₀_good).1, v₀.1, v₀.2, hv₀_good⟩
    have hnot_bad : ω ∉ badL (colorOf i) := fun hmem ↦
      hω_good (Set.mem_biUnion hcol_active hmem)
    simp only [badL, Set.mem_ofPred_eq, not_lt] at hnot_bad
    simpa only [P, Finset.card_map] using hnot_bad
  have hP_disj : ∀ i j : Fin r, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists] at hvi hvj
    rcases hvi with ⟨w₁, hw₁, hω₁, h_eq1⟩
    rcases hvj with ⟨w₂, hw₂, hω₂, h_eq2⟩
    have hsub_eq : (⟨w₁, hw₁⟩ : ↥B) = ⟨w₂, hw₂⟩ := Subtype.ext (h_eq1.trans h_eq2.symm)
    have hcol_eq : colorOf i = colorOf j := by
      rw [← hω₁, hsub_eq, hω₂]
    have h_symm_eq : usedColors.equivFin.symm i = usedColors.equivFin.symm j :=
      Subtype.ext hcol_eq
    exact hij (usedColors.equivFin.symm.injective h_symm_eq)
  have hP_union : Finset.univ.biUnion P = B := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨i, hvB, _⟩
      exact hvB
    · intro hvB
      have hmem_used : ω ⟨v, hvB⟩ ∈ usedColors :=
        Finset.mem_image_of_mem ω (Finset.mem_univ _)
      refine ⟨usedColors.equivFin ⟨ω ⟨v, hvB⟩, hmem_used⟩, hvB, ?_⟩
      simp only [colorOf, Equiv.symm_apply_apply]
  have hr_ub : (r : ℝ) ≤ (B.card : ℝ) / (n : ℝ) ^ (1 - ζ) := by
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 - ζ) := by positivity
    rw [le_div_iff₀ hrpow_pos]
    have hsum_card : ∑ i : Fin r, (P i).card = B.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hP_disj i j hij), hP_union]
    have hsum_real : ∑ i : Fin r, ((P i).card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast hsum_card
    calc
      (r : ℝ) * (n : ℝ) ^ (1 - ζ)
          = ∑ _i : Fin r, (n : ℝ) ^ (1 - ζ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin r, ((P i).card : ℝ) := Finset.sum_le_sum fun i _ ↦ hPi_size i
      _ = (B.card : ℝ) := hsum_real
  have hP_common : ∀ i : Fin r, ∀ S ⊆ P i, S.card = m →
      (n : ℝ) ^ (1 - ζ) + 1 ≤ ((⋂ v ∈ S, G.neighborSet v).ncard : ℝ) := by
    intro i S hSP hS_card
    have hcol_used : colorOf i ∈ usedColors := (usedColors.equivFin.symm i).2
    rcases Finset.mem_image.mp hcol_used with ⟨v₀, _, hv₀⟩
    have hv₀_good : colorOf i ∈ goodCols v₀.1 := by
      rw [← hv₀]
      exact hω_mem v₀
    have hL_M : colorOf i ∈ M.powersetCard ℓ := (Finset.mem_filter.mp hv₀_good).1
    rw [Finset.mem_powersetCard] at hL_M
    have hSB : S ⊆ B := hSP.trans (fun v hv ↦ by
      rw [← hP_union]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)
    have hL_sub_M : (colorOf i : Set V) ⊆ ⋂ v ∈ S, G.neighborSet v ∩ (M : Set V) := by
      intro x hxL
      rw [Set.mem_iInter₂]
      intro v hvS
      have hvP : v ∈ P i := hSP hvS
      simp only [P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right] at hvP
      rcases hvP with ⟨hvB, hωv⟩
      have hgood_v : colorOf i ∈ goodCols v := by
        rw [← hωv]
        exact hω_mem ⟨v, hvB⟩
      have hadj : G.Adj v x := (Finset.mem_filter.mp hgood_v).2.1 x hxL
      exact ⟨(G.mem_neighborSet v x).mpr hadj, Finset.mem_coe.mpr (hL_M.1 hxL)⟩
    have hM_ncard : (ℓ : ℝ) ≤ ((⋂ v ∈ S, G.neighborSet v ∩ (M : Set V)).ncard : ℝ) := by
      have hnat : ℓ ≤ (⋂ v ∈ S, G.neighborSet v ∩ (M : Set V)).ncard := by
        calc
          ℓ = (colorOf i).card := hL_M.2.symm
          _ = (colorOf i : Set V).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ (⋂ v ∈ S, G.neighborSet v ∩ (M : Set V)).ncard :=
                Set.ncard_le_ncard hL_sub_M (Set.toFinite _)
      exact_mod_cast hnat
    have hA_ncard : (n : ℝ) ^ (1 - ζ) + 1 ≤
        ((⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)).ncard : ℝ) := by
      by_contra hlt
      rw [not_le] at hlt
      have hbad := hM_no_bad S (Finset.mem_powersetCard.mpr ⟨hSB, hS_card⟩) hlt
      linarith
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hsub_G : (⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)) ⊆ ⋂ v ∈ S, G.neighborSet v := by
      intro x hx
      rw [Set.mem_iInter₂] at hx ⊢
      intro v hvS
      exact (hx v hvS).1
    have hle_G : ((⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)).ncard : ℝ) ≤
        ((⋂ v ∈ S, G.neighborSet v).ncard : ℝ) :=
      by exact_mod_cast Set.ncard_le_ncard hsub_G (Set.toFinite _)
    exact hA_ncard.trans hle_G
  exact ⟨r, P, hr_pos, hr_ub, hPi_size, hP_disj, hP_union, hP_common⟩

end HalfPartition

section MainLemma

/-- Common-neighborhood vertex partition: for `0 < ζ < 1 / 2` and `m ≥ 2`, there exists `ε₀ > 0`
such that for all `0 < ε ≤ ε₀` and every sufficiently large `n`-vertex graph `G` with all degrees
at least `n ^ (1 - ε)`, `V(G)` can be partitioned into `1 ≤ s ≤ n ^ ζ` parts such that any `m`
vertices in the same part have at least `n ^ (1 - ζ) + 1` common neighbors in `G`. -/
theorem graph_common_neighbor_partition (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V →
        (∀ v : V, (Fintype.card V : ℝ) ^ (1 - ε) ≤ ((G.neighborSet v).ncard : ℝ)) →
        ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ (Fintype.card V : ℝ) ^ ζ ∧
          ∃ P : Fin s → Set V,
            (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
            (⋃ i, P i) = Set.univ ∧
            ∀ i : Fin s, ∀ S : Set V, S ⊆ P i → S.ncard = m →
              (Fintype.card V : ℝ) ^ (1 - ζ) + 1 ≤
                ((⋂ v ∈ S, G.neighborSet v).ncard : ℝ) := by
  let ℓ : ℕ := Nat.ceil (2 * (m : ℝ) / ζ)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr (by positivity)
  let ε₀ : ℝ := min (ζ / 24) (ζ ^ 2 / (12 * (ℓ : ℝ)))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε_le ↦ ?_⟩
  have hε_half : ε < 1 / 2 := by
    have h1 : ε ≤ ζ / 24 := hε_le.trans (min_le_left _ _)
    linarith
  have hεζ₁ : 6 * ε ≤ ζ / 4 := by
    have h1 : ε ≤ ζ / 24 := hε_le.trans (min_le_left _ _)
    linarith
  have hεζ₂ : 12 * ε * (ℓ : ℝ) ≤ ζ ^ 2 := by
    have h2 : ε ≤ ζ ^ 2 / (12 * (ℓ : ℝ)) := hε_le.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 12 * (ℓ : ℝ))
    have hden_ne : (12 * (ℓ : ℝ)) ≠ 0 := by positivity
    calc
      12 * ε * (ℓ : ℝ) = ε * (12 * (ℓ : ℝ)) := by ring
      _ ≤ (ζ ^ 2 / (12 * (ℓ : ℝ))) * (12 * (ℓ : ℝ)) := hmul
      _ = ζ ^ 2 := div_mul_cancel₀ _ hden_ne
  obtain ⟨n_eq, hn_eq⟩ := bipartite_equipartition_minDegree ε hε0 hε_half
  obtain ⟨n_half, hn_half⟩ := half_partition ζ hζ0 hζ1 m hm ε hε0 hεζ₁ hεζ₂
  refine ⟨max 2 (max n_eq n_half), ?_⟩
  intro V _ G hn hdeg
  classical
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnn_eq : n_eq ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnn_half : n_half ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨A, B, hAB_disj, hAB_union, hA_card, hAdeg, hBdeg⟩ := hn_eq G hnn_eq hdeg
  have hsum_AB : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA_third : n / 3 ≤ A.card := by omega
  have hB_third : n / 3 ≤ B.card := by omega
  obtain ⟨r₁, P₁, hr₁_pos, hr₁_ub, _, hP₁_disj, hP₁_union, hP₁_common⟩ :=
    hn_half G A B hnn_half hA_third hB_ne hBdeg hAdeg
  obtain ⟨r₂, P₂, hr₂_pos, hr₂_ub, _, hP₂_disj, hP₂_union, hP₂_common⟩ :=
    hn_half G B A hnn_half hB_third hA_ne hAdeg hBdeg
  let s : ℕ := r₁ + r₂
  have hs_pos : 1 ≤ s := by omega
  have hs_ub : (s : ℝ) ≤ (n : ℝ) ^ ζ := by
    have hr_sum : (s : ℝ) = (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast rfl
    have hAB_real : (B.card : ℝ) + (A.card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : B.card + A.card = n)
    have hdiv_rpow : (n : ℝ) / (n : ℝ) ^ (1 - ζ) = (n : ℝ) ^ ζ := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      congr 1
      ring
    calc
      (s : ℝ) = (r₁ : ℝ) + (r₂ : ℝ) := hr_sum
      _ ≤ (B.card : ℝ) / (n : ℝ) ^ (1 - ζ) + (A.card : ℝ) / (n : ℝ) ^ (1 - ζ) := by gcongr
      _ = ((B.card : ℝ) + (A.card : ℝ)) / (n : ℝ) ^ (1 - ζ) := by ring
      _ = (n : ℝ) / (n : ℝ) ^ (1 - ζ) := by rw [hAB_real]
      _ = (n : ℝ) ^ ζ := hdiv_rpow
  let P : Fin s → Set V := fun k ↦
    if hk : (k : ℕ) < r₁ then (P₁ ⟨k, hk⟩ : Set V)
    else (P₂ ⟨(k : ℕ) - r₁, by omega⟩ : Set V)
  refine ⟨s, hs_pos, hs_ub, P, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : (i : ℕ) < r₁ <;> by_cases hj : (j : ℕ) < r₁
    · simp only [P, hi, hj, ↓reduceDIte]
      refine Finset.disjoint_coe.mpr (hP₁_disj ⟨i, hi⟩ ⟨j, hj⟩ fun heq ↦ hij ?_)
      exact Fin.ext (Fin.mk.inj heq)
    · simp only [P, hi, hj, ↓reduceDIte]
      refine Finset.disjoint_coe.mpr (Disjoint.mono ?_ ?_ hAB_disj.symm)
      · rw [← hP₁_union]
        exact Finset.subset_biUnion_of_mem P₁ (Finset.mem_univ _)
      · rw [← hP₂_union]
        exact Finset.subset_biUnion_of_mem P₂ (Finset.mem_univ _)
    · simp only [P, hi, hj, ↓reduceDIte]
      refine Finset.disjoint_coe.mpr (Disjoint.mono ?_ ?_ hAB_disj)
      · rw [← hP₂_union]
        exact Finset.subset_biUnion_of_mem P₂ (Finset.mem_univ _)
      · rw [← hP₁_union]
        exact Finset.subset_biUnion_of_mem P₁ (Finset.mem_univ _)
    · simp only [P, hi, hj, ↓reduceDIte]
      refine Finset.disjoint_coe.mpr (hP₂_disj ⟨(i : ℕ) - r₁, by omega⟩
        ⟨(j : ℕ) - r₁, by omega⟩ fun heq ↦ hij ?_)
      have hval : (i : ℕ) - r₁ = (j : ℕ) - r₁ := Fin.mk.inj heq
      exact Fin.ext (by omega)
  · apply Set.eq_univ_iff_forall.mpr
    intro v
    rw [Set.mem_iUnion]
    have hv_univ : v ∈ A ∪ B := by rw [hAB_union]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv_univ with hvA | hvB
    · rw [← hP₂_union, Finset.mem_biUnion] at hvA
      rcases hvA with ⟨j, _, hvPj⟩
      refine ⟨⟨r₁ + (j : ℕ), by omega⟩, ?_⟩
      have hnot : ¬ (r₁ + (j : ℕ) < r₁) := by omega
      simp only [P, hnot, ↓reduceDIte]
      simpa only [Nat.add_sub_cancel_left, Fin.eta] using Finset.mem_coe.mpr hvPj
    · rw [← hP₁_union, Finset.mem_biUnion] at hvB
      rcases hvB with ⟨i, _, hvPi⟩
      refine ⟨⟨(i : ℕ), by omega⟩, ?_⟩
      have hlt : (i : ℕ) < r₁ := i.isLt
      simp only [P, hlt, ↓reduceDIte, Fin.eta]
      exact Finset.mem_coe.mpr hvPi
  · intro i S hSP hS_card
    let Sfin : Finset V := S.toFinset
    have hSfin_card : Sfin.card = m := by
      rw [← Set.ncard_eq_toFinset_card' S]
      exact hS_card
    have hiInter : (⋂ v ∈ S, G.neighborSet v) = ⋂ v ∈ Sfin, G.neighborSet v := by
      ext x
      simp only [Set.mem_iInter, Sfin, Set.mem_toFinset]
    rw [hiInter]
    by_cases hi : (i : ℕ) < r₁
    · simp only [P, hi, ↓reduceDIte] at hSP
      have hSfin_sub : Sfin ⊆ P₁ ⟨i, hi⟩ := by
        intro v hv
        exact Finset.mem_coe.mp (hSP (Set.mem_toFinset.mp hv))
      exact hP₁_common ⟨i, hi⟩ Sfin hSfin_sub hSfin_card
    · simp only [P, hi, ↓reduceDIte] at hSP
      have hSfin_sub : Sfin ⊆ P₂ ⟨(i : ℕ) - r₁, by omega⟩ := by
        intro v hv
        exact Finset.mem_coe.mp (hSP (Set.mem_toFinset.mp hv))
      exact hP₂_common ⟨(i : ℕ) - r₁, by omega⟩ Sfin hSfin_sub hSfin_card

/-- Pairwise common-neighborhood vertex partition (`m = 2` specialization): for `0 < ζ < 1 / 2`,
there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀` and every sufficiently large `n`-vertex graph
`G` with all degrees at least `n ^ (1 - ε)`, `V(G)` can be partitioned into `1 ≤ s ≤ n ^ ζ` parts
such that every pair of distinct vertices in the same part has at least `n ^ (1 - ζ) + 1` common
neighbors in `G`. -/
theorem graph_pair_common_neighbor_partition (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V →
        (∀ v : V, (Fintype.card V : ℝ) ^ (1 - ε) ≤ ((G.neighborSet v).ncard : ℝ)) →
        ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ (Fintype.card V : ℝ) ^ ζ ∧
          ∃ P : Fin s → Set V,
            (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
            (⋃ i, P i) = Set.univ ∧
            ∀ i : Fin s, ∀ u ∈ P i, ∀ v ∈ P i, u ≠ v →
              (Fintype.card V : ℝ) ^ (1 - ζ) + 1 ≤
                ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := graph_common_neighbor_partition ζ hζ0 hζ1 2 (le_refl 2)
  refine ⟨ε₀, hε₀, fun ε hε0 hε_le ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain ε hε0 hε_le
  refine ⟨n₀, fun {V} _ G hn hdeg ↦ ?_⟩
  obtain ⟨s, hs1, hs_ub, P, hP_disj, hP_union, hP_common⟩ := hn₀ G hn hdeg
  refine ⟨s, hs1, hs_ub, P, hP_disj, hP_union, fun i u hu v hv huv ↦ ?_⟩
  have hsub : ({u, v} : Set V) ⊆ P i := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  have hcard : ({u, v} : Set V).ncard = 2 := Set.ncard_pair huv
  have hinter : (⋂ w ∈ ({u, v} : Set V), G.neighborSet w) = G.neighborSet u ∩ G.neighborSet v := by
    ext x
    simp
  rw [← hinter]
  exact hP_common i {u, v} hsub hcard

/-- Minimum-degree formulation of the common-neighborhood vertex partition using
`SimpleGraph.minDegree`. -/
theorem graph_common_neighbor_partition_minDegree (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (Fintype.card V : ℝ) ^ (1 - ε) ≤ (G.minDegree : ℝ) →
        ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ (Fintype.card V : ℝ) ^ ζ ∧
          ∃ P : Fin s → Set V,
            (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
            (⋃ i, P i) = Set.univ ∧
            ∀ i : Fin s, ∀ S : Set V, S ⊆ P i → S.ncard = m →
              (Fintype.card V : ℝ) ^ (1 - ζ) + 1 ≤
                ((⋂ v ∈ S, G.neighborSet v).ncard : ℝ) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := graph_common_neighbor_partition ζ hζ0 hζ1 m hm
  refine ⟨ε₀, hε₀, fun ε hε0 hε_le ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain ε hε0 hε_le
  refine ⟨n₀, fun G _ hn hmindeg ↦ ?_⟩
  refine hn₀ G hn fun v ↦ hmindeg.trans ?_
  have hle : G.minDegree ≤ (G.neighborSet v).ncard := by
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset]
    exact G.minDegree_le_degree v
  exact_mod_cast hle

end MainLemma

end Papers.arxiv_2605_11288

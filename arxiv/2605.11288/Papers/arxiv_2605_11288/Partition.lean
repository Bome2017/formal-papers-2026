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

public import Papers.arxiv_2605_11288.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2605_11288.Chernoff
import TauCeti.Data.Finset.Powerset

/-!
# Dependent Random Choice Tools for Common-Neighborhood Partitioning

Formalization of the equipartition and dependent random choice claims in Section 5.1
(`sec:part`: bipartite equipartition, Claim 1 `claim:M`, and Claim 2 `claim:R`) of Alberto
Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg, *"On $2$-factors of Hamiltonian
graphs"* (`arXiv:2605.11288`), inside `namespace Papers.arxiv_2605_11288` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Lemma 7 (`lm:part`,
`graph_common_neighbor_partition`) is assembled from these three results in
`Papers.arxiv_2605_11288.PartitionLemma`.

1. **Balanced bipartite subgraph with polynomially large minimum degree**
   (`bipartite_equipartition_minDegree`): a random equipartition $V(G) = A \cup B$ preserves
   degree $n^{1 - 2\varepsilon}$ across the cut when $\delta(G) \ge n^{1 - \varepsilon}$.
2. **Dependent random choice subset $M \subseteq A$** (`claim_M_subset`): choosing
   $M \subseteq A$ of size $\lfloor n^{6\varepsilon} \rfloor$ uniformly at random gives every
   $v \in B$ at least $n^{3\varepsilon}$ neighbors in $M$ while eliminating all bad $m$-tuples in
   $B$ with fewer than $n^{1-\zeta} + 1$ common neighbors in $A$ yet at least
   $\ell = \lceil 2m/\zeta \rceil$ common neighbors in $M$.
3. **Dense common-neighbor subsets in $B$** (`claim_R_common_neighbors`): every subset
   $T \subseteq A$ of size at least $n^{3\varepsilon}$ finds $R \subseteq B$ of size at least
   $n^{1-\zeta^2}$ with at least $\ell$ common neighbors in $T$.

## Main declarations

- `Papers.arxiv_2605_11288.bipartite_equipartition_minDegree`
- `Papers.arxiv_2605_11288.claim_M_subset`
- `Papers.arxiv_2605_11288.claim_R_common_neighbors`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.1 (`sec:part`, `main.tex:726-826`):
    - Bipartite equipartition (`main.tex:739-751`),
    - Claim 1 (`claim:M`, `main.tex:761-763`),
    - Claim 2 (`claim:R`, `main.tex:788-790`).
-/

public section

noncomputable section

open scoped Finset
open MeasureTheory ProbabilityTheory Set SimpleGraph

namespace Papers.arxiv_2605_11288

/-! ### Section 1: Asymptotic Thresholds and Combinatorial Helpers -/

section Helpers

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

private lemma exists_mem_of_uniformOn_measureReal_lt_one {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (𝒰 : Finset Ω) (h𝒰 : 𝒰.Nonempty)
    {bad : Set Ω} (hbad : (uniformOn (𝒰 : Set Ω)).real bad < 1) :
    ∃ x ∈ 𝒰, x ∉ bad := by
  classical
  have hprob : IsProbabilityMeasure (uniformOn (𝒰 : Set Ω)) :=
    isProbabilityMeasure_uniformOn 𝒰.finite_toSet h𝒰
  have hnot : ¬ (𝒰 : Set Ω) ⊆ bad := by
    intro hsub
    have h1 : (1 : ℝ) ≤ (uniformOn (𝒰 : Set Ω)).real bad := by
      calc
        (1 : ℝ) = (uniformOn (𝒰 : Set Ω)).real (𝒰 : Set Ω) := by
          rw [measureReal_def, uniformOn_self 𝒰.finite_toSet h𝒰, ENNReal.toReal_one]
        _ ≤ (uniformOn (𝒰 : Set Ω)).real bad := measureReal_mono hsub (measure_ne_top _ _)
    linarith
  rw [Set.not_subset] at hnot
  exact hnot

private lemma div_choose_le_pow {a q ℓ : ℕ} (hℓq : ℓ ≤ q) (hqa : q ≤ a) (hℓa : ℓ < a) :
    ((a - ℓ).choose (q - ℓ) : ℝ) / (a.choose q : ℝ) ≤
      ((q : ℝ) / ((a - ℓ : ℕ) : ℝ)) ^ ℓ := by
  have haq_pos : 0 < a.choose q := Nat.choose_pos hqa
  have haℓ_pos : 0 < a.choose ℓ := Nat.choose_pos (hℓq.trans hqa)
  have hcm := Nat.choose_mul (n := a) hℓq
  have hratio : ((a - ℓ).choose (q - ℓ) : ℝ) / (a.choose q : ℝ) =
      (q.choose ℓ : ℝ) / (a.choose ℓ : ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast (by linarith : (a - ℓ).choose (q - ℓ) * a.choose ℓ = q.choose ℓ * a.choose q)
  have hdesc : (q.choose ℓ : ℝ) / (a.choose ℓ : ℝ) =
      (q.descFactorial ℓ : ℝ) / (a.descFactorial ℓ : ℝ) := by
    have hq_desc : (ℓ.factorial : ℝ) * (q.choose ℓ : ℝ) = (q.descFactorial ℓ : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose q ℓ).symm
    have ha_desc : (ℓ.factorial : ℝ) * (a.choose ℓ : ℝ) = (a.descFactorial ℓ : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a ℓ).symm
    have hadesc_pos : 0 < a.descFactorial ℓ :=
      Nat.descFactorial_pos.mpr (hℓq.trans hqa)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      (q.choose ℓ : ℝ) * (a.descFactorial ℓ : ℝ)
          = (q.choose ℓ : ℝ) * ((ℓ.factorial : ℝ) * (a.choose ℓ : ℝ)) := by rw [ha_desc]
      _ = ((ℓ.factorial : ℝ) * (q.choose ℓ : ℝ)) * (a.choose ℓ : ℝ) := by ring
      _ = (q.descFactorial ℓ : ℝ) * (a.choose ℓ : ℝ) := by rw [hq_desc]
  rw [hratio, hdesc, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  calc
    ∏ i ∈ Finset.range ℓ, ((q - i : ℕ) : ℝ) / ((a - i : ℕ) : ℝ)
        ≤ ∏ _i ∈ Finset.range ℓ, (q : ℝ) / ((a - ℓ : ℕ) : ℝ) := by
          gcongr with i hi
          · exact_mod_cast Nat.sub_pos_of_lt hℓa
          · exact Nat.sub_le q i
          · exact (Finset.mem_range.mp hi).le
    _ = ((q : ℝ) / ((a - ℓ : ℕ) : ℝ)) ^ ℓ := by
          rw [Finset.prod_const, Finset.card_range]

private lemma uniformOn_powersetCard_subset_le {V : Type*}
    [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
    {A L : Finset V} {q ℓ : ℕ} (hLA : L ⊆ A) (hL : L.card = ℓ)
    (hℓq : ℓ ≤ q) (hqa : q ≤ A.card) (hℓa : ℓ < A.card) :
    (uniformOn (A.powersetCard q : Set (Finset V))).real {M : Finset V | L ⊆ M} ≤
      ((q : ℝ) / ((A.card - ℓ : ℕ) : ℝ)) ^ ℓ := by
  classical
  let s : Finset (Finset V) := A.powersetCard q
  let F : Finset (Finset V) := s.filter fun M ↦ L ⊆ M
  have hinter : (s : Set (Finset V)) ∩ {M : Finset V | L ⊆ M} = (F : Set (Finset V)) := by
    ext M
    simp [F]
  have hmeas : (uniformOn (s : Set (Finset V))).real {M : Finset V | L ⊆ M} =
      (F.card : ℝ) / (s.card : ℝ) := by
    rw [measureReal_def, ← uniformOn_inter_self s.finite_toSet, hinter,
      uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hF_eq : F = (A.powersetCard q).filter fun M ↦ #(M ∩ L) = ℓ := by
    ext M
    simp only [F, s, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun ⟨hM, hLM⟩ ↦ ⟨hM, ?_⟩, fun ⟨hM, hML⟩ ↦ ⟨hM, ?_⟩⟩
    · rw [Finset.inter_eq_right.mpr hLM, hL]
    · have hsub : M ∩ L = L := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro x hx
      rw [← hsub] at hx
      exact (Finset.mem_inter.mp hx).1
  have hFcard : F.card = (A.card - ℓ).choose (q - ℓ) := by
    rw [hF_eq, Finset.card_filter_powersetCard_card_inter A L hℓq,
      Finset.inter_eq_right.mpr hLA, hL, Nat.choose_self, one_mul,
      Finset.card_sdiff_of_subset hLA, hL]
  have hscard : s.card = A.card.choose q := Finset.card_powersetCard q A
  rw [hmeas, hFcard, hscard]
  exact div_choose_le_pow hℓq hqa hℓa

private lemma nat_le_sub_add_mul_choose {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    d ≤ (ℓ - 1) + ℓ * d.choose ℓ := by
  by_cases hd : d < ℓ
  · omega
  · have hℓd : ℓ ≤ d := Nat.le_of_not_lt hd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    have hmul := Nat.add_one_mul_choose_eq d' ℓ'
    have hpos : 1 ≤ d'.choose ℓ' := Nat.choose_pos (by omega)
    have hle : d' + 1 ≤ (d' + 1) * d'.choose ℓ' := Nat.le_mul_of_pos_right _ hpos
    rw [hmul, mul_comm] at hle
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    omega

private lemma ncard_iInter_neighborSet_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S A : Finset V} (hS : S.Nonempty) :
    ((⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)).ncard : ℝ) =
      ((A.filter fun u ↦ ∀ v ∈ S, G.Adj v u).card : ℝ) := by
  have heq : (⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)) =
      ((A.filter fun u ↦ ∀ v ∈ S, G.Adj v u) : Set V) := by
    ext u
    simp only [Set.mem_iInter, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
      Finset.mem_filter]
    constructor
    · intro h
      rcases hS with ⟨v₀, hv₀⟩
      exact ⟨(h v₀ hv₀).2, fun v hv ↦ (h v hv).1⟩
    · intro ⟨huA, hadj⟩ v hv
      exact ⟨hadj v hv, huA⟩
  rw [heq, Set.ncard_coe_finset]

end Helpers

/-! ### Section 2: Balanced Bipartite Equipartition with High Minimum Degree -/

section Equipartition

/-- Given `0 < ε < 1 / 2` and a sufficiently large graph `G` with minimum degree at least
`n ^ (1 - ε)`, there exists a vertex bipartition `V = A ∪ B` with `|A| = ⌊n / 2⌋` such that
every vertex has at least `n ^ (1 - 2 * ε)` neighbors in the opposite part. -/
theorem bipartite_equipartition_minDegree (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      (∀ v : V, (Fintype.card V : ℝ) ^ (1 - ε) ≤ ((G.neighborSet v).ncard : ℝ)) →
      ∃ A B : Finset V,
        Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = Fintype.card V / 2 ∧
        (∀ v ∈ A, (Fintype.card V : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ B).card : ℝ)) ∧
        (∀ v ∈ B, (Fintype.card V : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ A).card : ℝ)) := by
  have hα : 0 < 1 - ε := by linarith
  obtain ⟨n₁, _, hn₁⟩ := exists_nat_rpow_ge hε0 4
  obtain ⟨n₂, _, hn₂⟩ :=
    exists_nat_mul_exp_neg_rpow_lt (c := 5 / 324) (α := 1 - ε) (C := 1 / 2)
      (by norm_num) hα (by norm_num)
  refine ⟨max 6 (max n₁ n₂), ?_⟩
  intro V _ _ G _ hn hdeg
  let n : ℕ := Fintype.card V
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hnn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnn₂ : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpow_eps : (4 : ℝ) ≤ (n : ℝ) ^ ε := hn₁ n hnn₁
  have hexp_lt : (n : ℝ) * Real.exp (-(5 / 324) * (n : ℝ) ^ (1 - ε)) < 1 / 2 := hn₂ n hnn₂
  let k : ℕ := n / 2
  have hk_le : k ≤ n := Nat.div_le_self n 2
  have hk_lb : (5 / 12 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have hnat : 5 * n ≤ 12 * k := by omega
    have hreal : (5 : ℝ) * (n : ℝ) ≤ 12 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_ub : (k : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have hnat : 2 * k ≤ n := by omega
    have hreal : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  let 𝒰 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
  have h𝒰 : 𝒰.Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ] using hk_le)
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Finset V) := uniformOn (𝒰 : Set (Finset V))
  let badV (v : V) : Set (Finset V) :=
    {A : Finset V | (1 / 3 : ℝ) * (((G.neighborFinset v).card : ℝ) * k / n) ≤
      |(#(A ∩ G.neighborFinset v) : ℝ) - ((G.neighborFinset v).card : ℝ) * k / n|}
  have hbadV_le : ∀ v : V, μ.real (badV v) ≤ 2 * Real.exp (-(5 / 324) * (n : ℝ) ^ (1 - ε)) := by
    intro v
    have hcher := chernoff_powersetCard_inter_abs_ge (G.neighborFinset v) hk_le
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hd_ge : (n : ℝ) ^ (1 - ε) ≤ ((G.neighborFinset v).card : ℝ) := by
      have hcard : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
        rw [← Set.ncard_coe_finset (G.neighborFinset v), G.coe_neighborFinset v]
      rw [hcard]
      exact hdeg v
    have hμ_ge : (5 / 12 : ℝ) * (n : ℝ) ^ (1 - ε) ≤
        ((G.neighborFinset v).card : ℝ) * k / n := by
      calc
        (5 / 12 : ℝ) * (n : ℝ) ^ (1 - ε)
            ≤ ((k : ℝ) / (n : ℝ)) * ((G.neighborFinset v).card : ℝ) := by
              gcongr
        _ = ((G.neighborFinset v).card : ℝ) * k / n := by ring
    refine hcher.trans ?_
    gcongr
    linarith
  have hbad_lt : μ.real (⋃ v ∈ (Finset.univ : Finset V), badV v) < 1 := by
    calc
      μ.real (⋃ v ∈ (Finset.univ : Finset V), badV v)
          ≤ ∑ v ∈ (Finset.univ : Finset V), μ.real (badV v) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ (Finset.univ : Finset V), 2 * Real.exp (-(5 / 324) * (n : ℝ) ^ (1 - ε)) :=
            Finset.sum_le_sum fun v _ ↦ hbadV_le v
      _ = 2 * ((n : ℝ) * Real.exp (-(5 / 324) * (n : ℝ) ^ (1 - ε))) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
            ring
      _ < 1 := by linarith
  obtain ⟨A, hA𝒰, hAbad⟩ := exists_mem_of_uniformOn_measureReal_lt_one 𝒰 h𝒰 hbad_lt
  have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA𝒰).2
  let B : Finset V := Finset.univ \ A
  refine ⟨A, B, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ A), hAcard, ?_⟩
  have hgood : ∀ v : V,
      (n : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ A).card : ℝ) ∧
      (n : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ B).card : ℝ) := by
    intro v
    have hnot : ¬ (1 / 3 : ℝ) * (((G.neighborFinset v).card : ℝ) * k / n) ≤
        |(#(A ∩ G.neighborFinset v) : ℝ) - ((G.neighborFinset v).card : ℝ) * k / n| := by
      intro hmem
      exact hAbad (Set.mem_biUnion (Finset.mem_univ v) hmem)
    have hlt := lt_of_not_ge hnot
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
    have hd_ge : (n : ℝ) ^ (1 - ε) ≤ ((G.neighborFinset v).card : ℝ) := by
      have hcard : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
        rw [← Set.ncard_coe_finset (G.neighborFinset v), G.coe_neighborFinset v]
      rw [hcard]
      exact hdeg v
    have hrpow_bound : (n : ℝ) ^ (1 - 2 * ε) ≤ (1 / 4 : ℝ) * ((G.neighborFinset v).card : ℝ) := by
      have hsplit : (n : ℝ) ^ (1 - ε) = (n : ℝ) ^ ε * (n : ℝ) ^ (1 - 2 * ε) := by
        rw [← Real.rpow_add hn_pos]
        ring_nf
      have h4 : (n : ℝ) ^ (1 - 2 * ε) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (1 - ε) := by
        rw [hsplit]
        have hrpow_nn : 0 ≤ (n : ℝ) ^ (1 - 2 * ε) := by positivity
        nlinarith
      exact h4.trans (by gcongr)
    have hd_nn : (0 : ℝ) ≤ ((G.neighborFinset v).card : ℝ) := by positivity
    have hA_bound : (n : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ A).card : ℝ) := by
      have hμ_ge : (5 / 12 : ℝ) * ((G.neighborFinset v).card : ℝ) ≤
          ((G.neighborFinset v).card : ℝ) * k / n := by
        calc
          (5 / 12 : ℝ) * ((G.neighborFinset v).card : ℝ)
              ≤ ((k : ℝ) / (n : ℝ)) * ((G.neighborFinset v).card : ℝ) := by gcongr
          _ = ((G.neighborFinset v).card : ℝ) * k / n := by ring
      rw [Finset.inter_comm]
      linarith
    have hB_bound : (n : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ B).card : ℝ) := by
      have hsum : (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ B).card =
          (G.neighborFinset v).card := by
        rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
          Finset.union_sdiff_of_subset (Finset.subset_univ A), Finset.inter_univ]
        exact disjoint_sdiff_self_right.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsumR : ((G.neighborFinset v ∩ A).card : ℝ) + ((G.neighborFinset v ∩ B).card : ℝ) =
          ((G.neighborFinset v).card : ℝ) := by exact_mod_cast hsum
      have hμ_le : ((G.neighborFinset v).card : ℝ) * k / n ≤
          (1 / 2 : ℝ) * ((G.neighborFinset v).card : ℝ) := by
        calc
          ((G.neighborFinset v).card : ℝ) * k / n
              = ((k : ℝ) / (n : ℝ)) * ((G.neighborFinset v).card : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) * ((G.neighborFinset v).card : ℝ) := by gcongr
      rw [Finset.inter_comm] at hhi
      linarith
    exact ⟨hA_bound, hB_bound⟩
  exact ⟨fun v _ ↦ (hgood v).2, fun v _ ↦ (hgood v).1⟩

end Equipartition

/-! ### Section 3: Dependent Random Choice Subset `M ⊆ A` (Claim 1) -/

section ClaimM

/-- Claim 1 (`claim:M`): for `0 < ζ < 1 / 2`, `2 ≤ m`, `ℓ = ⌈2 * m / ζ⌉`, `0 < ε` with
`6 * ε ≤ ζ / 4`, and sufficiently large `n`, given `A, B : Finset V` with `n / 3 ≤ #A` and
`#(N_G(v) ∩ A) ≥ n ^ (1 - 2 * ε)` for all `v ∈ B`, there exists `M ⊆ A` of size `⌊n ^ (6 * ε)⌋`
such that every `v ∈ B` has at least `n ^ (3 * ε)` neighbors in `M` and no `m`-subset of `B` is
bad for `M`. -/
theorem claim_M_subset (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2)
    (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε0 : 0 < ε) (hεζ : 6 * ε ≤ ζ / 4) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V),
      n₀ ≤ Fintype.card V →
      Fintype.card V / 3 ≤ A.card →
      (∀ v ∈ B, (Fintype.card V : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset v ∩ A).card : ℝ)) →
      ∃ M ⊆ A,
        M.card = Nat.floor ((Fintype.card V : ℝ) ^ (6 * ε)) ∧
        (∀ v ∈ B, (Fintype.card V : ℝ) ^ (3 * ε) ≤ ((G.neighborFinset v ∩ M).card : ℝ)) ∧
        ∀ S ∈ B.powersetCard m,
          ((⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)).ncard : ℝ) <
              (Fintype.card V : ℝ) ^ (1 - ζ) + 1 →
            ((⋂ v ∈ S, G.neighborSet v ∩ (M : Set V)).ncard : ℝ) <
              (Nat.ceil (2 * (m : ℝ) / ζ) : ℝ) := by
  let ℓ : ℕ := Nat.ceil (2 * (m : ℝ) / ζ)
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr (by positivity)
  have hζℓ : 2 * (m : ℝ) ≤ ζ * (ℓ : ℝ) := by
    have hceil : 2 * (m : ℝ) / ζ ≤ (ℓ : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hζ0).mp hceil |>.trans_eq (mul_comm _ _)
  have h6ε_pos : 0 < 6 * ε := by linarith
  have h1_6ε_pos : 0 < 1 - 6 * ε := by linarith
  have h4ε_pos : 0 < 4 * ε := by linarith
  obtain ⟨n₁, _, hn₁⟩ := exists_nat_rpow_ge h6ε_pos (2 * (ℓ : ℝ))
  obtain ⟨n₂, _, hn₂⟩ := exists_nat_rpow_ge hε0 4
  obtain ⟨n₃, _, hn₃⟩ := exists_nat_rpow_ge h1_6ε_pos 4
  obtain ⟨n₄, _, hn₄⟩ :=
    exists_nat_mul_exp_neg_rpow_lt (c := 1 / 16) (α := 4 * ε) (C := 1 / 2)
      (by norm_num) h4ε_pos (by norm_num)
  let N₅ : ℕ := max (12 * ℓ + 12) (Nat.ceil (2 * (8 : ℝ) ^ ℓ) + 1)
  refine ⟨max N₅ (max n₁ (max n₂ (max n₃ n₄))), ?_⟩
  intro V _ _ G _ A B hn hAcard hBdeg
  let n : ℕ := Fintype.card V
  have hnN₅ : N₅ ≤ n := (le_max_left _ _).trans hn
  have hnn₁ : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnn₂ : n₂ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hnn₃ : n₃ ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hnn₄ : n₄ ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hn12 : 12 * ℓ + 12 ≤ n := (le_max_left _ _).trans hnN₅
  have hn8 : Nat.ceil (2 * (8 : ℝ) ^ ℓ) + 1 ≤ n := (le_max_right _ _).trans hnN₅
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h2ℓ_le : 2 * (ℓ : ℝ) ≤ (n : ℝ) ^ (6 * ε) := hn₁ n hnn₁
  have h4_le_eps : (4 : ℝ) ≤ (n : ℝ) ^ ε := hn₂ n hnn₂
  have h4_le_1_6ε : (4 : ℝ) ≤ (n : ℝ) ^ (1 - 6 * ε) := hn₃ n hnn₃
  have hexp_lt : (n : ℝ) * Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (4 * ε)) < 1 / 2 := hn₄ n hnn₄
  let q : ℕ := Nat.floor ((n : ℝ) ^ (6 * ε))
  have hq_le_rpow : (q : ℝ) ≤ (n : ℝ) ^ (6 * ε) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hrpow_lt_q : (n : ℝ) ^ (6 * ε) - 1 < (q : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ (6 * ε))
    linarith
  have hq_half : (1 / 2 : ℝ) * (n : ℝ) ^ (6 * ε) ≤ (q : ℝ) := by
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    linarith
  have hℓq : ℓ ≤ q := by
    refine Nat.le_floor ?_
    have hℓ1' : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    linarith
  have h6ε_le_quarter : (n : ℝ) ^ (6 * ε) ≤ (n : ℝ) / 4 := by
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - 6 * ε) * (n : ℝ) ^ (6 * ε) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
      exact (Real.rpow_one _).symm
    have hnn : 0 ≤ (n : ℝ) ^ (6 * ε) := by positivity
    nlinarith
  have hqA : q ≤ A.card := by
    have hq_nat : 4 * q ≤ n := by
      have : (4 : ℝ) * (q : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have h_div : n ≤ 4 * (n / 3) := by omega
    exact (by omega : q ≤ n / 3).trans hAcard
  have hA_sub_ℓ_ge : (n : ℝ) / 4 ≤ ((A.card - ℓ : ℕ) : ℝ) := by
    have h_nat : 3 * n ≤ 12 * (A.card - ℓ) := by omega
    have h_real : (3 : ℝ) * (n : ℝ) ≤ 12 * ((A.card - ℓ : ℕ) : ℝ) := by exact_mod_cast h_nat
    linarith
  have hℓA : ℓ < A.card := by omega
  let 𝒰 : Finset (Finset V) := A.powersetCard q
  have h𝒰 : 𝒰.Nonempty := Finset.powersetCard_nonempty.mpr hqA
  let _ : MeasurableSpace (Finset V) := ⊤
  let _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Finset V) := uniformOn (𝒰 : Set (Finset V))
  let badDegV (v : V) : Set (Finset V) :=
    {M : Finset V | (#(M ∩ (G.neighborFinset v ∩ A)) : ℝ) < (n : ℝ) ^ (3 * ε)}
  let badDeg : Set (Finset V) := ⋃ v ∈ B, badDegV v
  have hbadDeg_lt : μ.real badDeg < 1 / 2 := by
    have hterm : ∀ v ∈ B, μ.real (badDegV v) ≤ Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (4 * ε)) := by
      intro v hvB
      let S_v : Finset V := G.neighborFinset v ∩ A
      have hμ_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (4 * ε) ≤ (#(A ∩ S_v) : ℝ) * q / A.card := by
        have hAS : A ∩ S_v = S_v := Finset.inter_eq_right.mpr Finset.inter_subset_right
        have hSv_ge : (n : ℝ) ^ (1 - 2 * ε) ≤ (#S_v : ℝ) := hBdeg v hvB
        have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ A
        have hnum : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * ε) * (n : ℝ) ^ (6 * ε) ≤
            (#(A ∩ S_v) : ℝ) * q := by
          rw [hAS]
          have : (0 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ε) := by positivity
          calc
            (1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * ε) * (n : ℝ) ^ (6 * ε)
                = (n : ℝ) ^ (1 - 2 * ε) * ((1 / 2 : ℝ) * (n : ℝ) ^ (6 * ε)) := by ring
            _ ≤ (#S_v : ℝ) * (q : ℝ) := by gcongr
        have hpow : (n : ℝ) ^ (1 - 2 * ε) * (n : ℝ) ^ (6 * ε) = (n : ℝ) * (n : ℝ) ^ (4 * ε) := by
          rw [← Real.rpow_add hn_pos]
          conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
        rw [mul_assoc, hpow] at hnum
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < A.card))]
        calc
          (1 / 2 : ℝ) * (n : ℝ) ^ (4 * ε) * (A.card : ℝ)
              ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (4 * ε) * (n : ℝ) := by gcongr
          _ = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (4 * ε)) := by ring
          _ ≤ (#(A ∩ S_v) : ℝ) * (q : ℝ) := hnum
      have hsub : badDegV v ⊆ {M : Finset V |
          (#(M ∩ S_v) : ℝ) ≤ (1 - 1 / 2 : ℝ) * ((#(A ∩ S_v) : ℝ) * q / A.card)} := by
        intro M hM
        simp only [Set.mem_ofPred_eq] at hM ⊢
        have hrpow_split : (n : ℝ) ^ (4 * ε) = (n : ℝ) ^ ε * (n : ℝ) ^ (3 * ε) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
        have hrpow_nn : 0 ≤ (n : ℝ) ^ (3 * ε) := by positivity
        have h14 : (n : ℝ) ^ (3 * ε) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (4 * ε) := by
          rw [hrpow_split]
          nlinarith
        have h12 : (1 / 4 : ℝ) * (n : ℝ) ^ (4 * ε) ≤
            (1 - 1 / 2 : ℝ) * ((#(A ∩ S_v) : ℝ) * q / A.card) := by linarith
        exact hM.le.trans (h14.trans h12)
      have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn 𝒰.finite_toSet h𝒰
      have hcher := chernoff_finset_powersetCard_inter_le_one_sub_mul A S_v hqA
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hcher.trans ?_)
      gcongr
      linarith
    calc
      μ.real badDeg ≤ ∑ v ∈ B, μ.real (badDegV v) := measureReal_biUnion_finset_le B badDegV
      _ ≤ ∑ _v ∈ B, Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (4 * ε)) :=
            Finset.sum_le_sum fun v hv ↦ hterm v hv
      _ = (B.card : ℝ) * Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (4 * ε)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (4 * ε)) := by
            gcongr
            exact_mod_cast Finset.card_le_univ B
      _ < 1 / 2 := hexp_lt
  let badSets : Finset (Finset V) :=
    (B.powersetCard m).filter fun S ↦
      ((⋂ v ∈ S, G.neighborSet v ∩ (A : Set V)).ncard : ℝ) < (n : ℝ) ^ (1 - ζ) + 1
  let badTuple : Set (Finset V) :=
    ⋃ S ∈ badSets,
      ⋃ L ∈ (A.filter fun u ↦ ∀ v ∈ S, G.Adj v u).powersetCard ℓ,
        {M : Finset V | L ⊆ M}
  have hbadTuple_lt : μ.real badTuple < 1 / 2 := by
    have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn 𝒰.finite_toSet h𝒰
    have hpair_le : ∀ S ∈ badSets,
        ∀ L ∈ (A.filter fun u ↦ ∀ v ∈ S, G.Adj v u).powersetCard ℓ,
          μ.real {M : Finset V | L ⊆ M} ≤ (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ := by
      intro S _ L hL
      rw [Finset.mem_powersetCard] at hL
      have hLA : L ⊆ A := hL.1.trans (Finset.filter_subset _ _)
      have hsub_le := uniformOn_powersetCard_subset_le hLA hL.2 hℓq hqA hℓA
      refine hsub_le.trans ?_
      gcongr
      have hsubℓ_pos : (0 : ℝ) < ((A.card - ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hℓA
      rw [div_le_iff₀ hsubℓ_pos]
      have h4q_eq : 4 * (n : ℝ) ^ (6 * ε - 1) * ((A.card - ℓ : ℕ) : ℝ) ≥
          4 * (n : ℝ) ^ (6 * ε - 1) * ((n : ℝ) / 4) := by
        gcongr
      have hpow_eq : (n : ℝ) ^ (6 * ε - 1) * (n : ℝ) = (n : ℝ) ^ (6 * ε) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      calc
        (q : ℝ) ≤ (n : ℝ) ^ (6 * ε) := hq_le_rpow
        _ = 4 * (n : ℝ) ^ (6 * ε - 1) * ((n : ℝ) / 4) := by
              rw [← hpow_eq]
              ring
        _ ≤ 4 * (n : ℝ) ^ (6 * ε - 1) * ((A.card - ℓ : ℕ) : ℝ) := h4q_eq
    have hS_le : ∀ S ∈ badSets,
        μ.real (⋃ L ∈ (A.filter fun u ↦ ∀ v ∈ S, G.Adj v u).powersetCard ℓ,
          {M : Finset V | L ⊆ M}) ≤
          (2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ * (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ := by
      intro S hS
      have hS' := hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS'
      let N_S : Finset V := A.filter fun u ↦ ∀ v ∈ S, G.Adj v u
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hNS_lt : (N_S.card : ℝ) < (n : ℝ) ^ (1 - ζ) + 1 := by
        rw [← ncard_iInter_neighborSet_inter_eq G hS_ne]
        exact hS'.2
      have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ζ) :=
        Real.one_le_rpow hn_ge_one (by linarith)
      have hNS_le : (N_S.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ζ) := by linarith
      have hcard_L : ((N_S.powersetCard ℓ).card : ℝ) ≤ (2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ := by
        calc
          ((N_S.powersetCard ℓ).card : ℝ)
              = (N_S.card.choose ℓ : ℝ) := by rw [Finset.card_powersetCard]
          _ ≤ ((N_S.card ^ ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_pow N_S.card ℓ
          _ = (N_S.card : ℝ) ^ ℓ := by push_cast; rfl
          _ ≤ (2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ := by gcongr
      calc
        μ.real (⋃ L ∈ N_S.powersetCard ℓ, {M : Finset V | L ⊆ M})
            ≤ ∑ L ∈ N_S.powersetCard ℓ, μ.real {M : Finset V | L ⊆ M} :=
              measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _L ∈ N_S.powersetCard ℓ, (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ :=
              Finset.sum_le_sum fun L hL ↦ hpair_le S hS L hL
        _ = ((N_S.powersetCard ℓ).card : ℝ) * (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ * (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ := by gcongr
    have hbadSets_card : (badSets.card : ℝ) ≤ (n : ℝ) ^ m := by
      calc
        (badSets.card : ℝ) ≤ ((B.powersetCard m).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (B.card.choose m : ℝ) := by rw [Finset.card_powersetCard]
        _ ≤ ((B.card ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_pow B.card m
        _ = (B.card : ℝ) ^ m := by push_cast; rfl
        _ ≤ (n : ℝ) ^ m := by
              gcongr
              exact_mod_cast Finset.card_le_univ B
    have hprod_le : (n : ℝ) ^ m * ((2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ *
        (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ) ≤ (8 : ℝ) ^ ℓ * (n : ℝ) ^ (-1 : ℝ) := by
      have hexp_eval : (n : ℝ) ^ m * ((2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ *
          (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ) =
          (8 : ℝ) ^ ℓ * (n : ℝ) ^ ((m : ℝ) + (6 * ε - ζ) * (ℓ : ℝ)) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (n : ℝ) m,
          ← Real.rpow_natCast ((n : ℝ) ^ (1 - ζ)) ℓ,
          ← Real.rpow_natCast ((n : ℝ) ^ (6 * ε - 1)) ℓ,
          ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
        have h24 : (2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ = (8 : ℝ) ^ ℓ := by
          rw [← mul_pow]
          norm_num
        calc
          (n : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ ℓ * (n : ℝ) ^ ((1 - ζ) * (ℓ : ℝ)) *
              ((4 : ℝ) ^ ℓ * (n : ℝ) ^ ((6 * ε - 1) * (ℓ : ℝ))))
              = (2 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ *
                  ((n : ℝ) ^ (m : ℝ) *
                    ((n : ℝ) ^ ((1 - ζ) * (ℓ : ℝ)) * (n : ℝ) ^ ((6 * ε - 1) * (ℓ : ℝ)))) := by
                ring
          _ = (8 : ℝ) ^ ℓ * (n : ℝ) ^ ((m : ℝ) + (6 * ε - ζ) * (ℓ : ℝ)) := by
                rw [h24, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
                congr 2
                ring
      rw [hexp_eval]
      have hexp_le : (m : ℝ) + (6 * ε - ζ) * (ℓ : ℝ) ≤ -1 := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      gcongr
    calc
      μ.real badTuple
          ≤ ∑ S ∈ badSets,
              μ.real (⋃ L ∈ (A.filter fun u ↦ ∀ v ∈ S, G.Adj v u).powersetCard ℓ,
                {M : Finset V | L ⊆ M}) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ badSets,
            (2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ * (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ :=
            Finset.sum_le_sum fun S hS ↦ hS_le S hS
      _ = (badSets.card : ℝ) * ((2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ *
            (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ m * ((2 * (n : ℝ) ^ (1 - ζ)) ^ ℓ *
            (4 * (n : ℝ) ^ (6 * ε - 1)) ^ ℓ) := by gcongr
      _ ≤ (8 : ℝ) ^ ℓ * (n : ℝ) ^ (-1 : ℝ) := hprod_le
      _ < 1 / 2 := by
            rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hn_pos]
            have hceil : 2 * (8 : ℝ) ^ ℓ + 1 ≤ (n : ℝ) := by
              have h1 : (Nat.ceil (2 * (8 : ℝ) ^ ℓ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn8
              linarith [Nat.le_ceil (2 * (8 : ℝ) ^ ℓ)]
            linarith
  have hbad_lt : μ.real (badDeg ∪ badTuple) < 1 := by
    have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn 𝒰.finite_toSet h𝒰
    calc
      μ.real (badDeg ∪ badTuple) ≤ μ.real badDeg + μ.real badTuple := measureReal_union_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hbadDeg_lt hbadTuple_lt
      _ = 1 := by norm_num
  obtain ⟨M, hM𝒰, hMgood⟩ := exists_mem_of_uniformOn_measureReal_lt_one 𝒰 h𝒰 hbad_lt
  rw [Finset.mem_powersetCard] at hM𝒰
  refine ⟨M, hM𝒰.1, hM𝒰.2, ?_, ?_⟩
  · intro v hvB
    have hnot : M ∉ badDegV v := fun hmem ↦ hMgood (Or.inl (Set.mem_biUnion hvB hmem))
    simp only [badDegV, Set.mem_ofPred_eq, not_lt] at hnot
    have hinter : M ∩ (G.neighborFinset v ∩ A) = G.neighborFinset v ∩ M := by
      ext u
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨huM, huN, _⟩ ↦ ⟨huN, huM⟩, fun ⟨huN, huM⟩ ↦ ⟨huM, huN, hM𝒰.1 huM⟩⟩
    rwa [← hinter]
  · intro S hS hlt
    by_contra hge
    rw [not_lt] at hge
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
    rw [ncard_iInter_neighborSet_inter_eq G hS_ne] at hge
    change (ℓ : ℝ) ≤ ((M.filter fun u ↦ ∀ v ∈ S, G.Adj v u).card : ℝ) at hge
    have hℓ_le_card : ℓ ≤ (M.filter fun u ↦ ∀ v ∈ S, G.Adj v u).card := by exact_mod_cast hge
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hℓ_le_card
    have hL_in : L ∈ (A.filter fun u ↦ ∀ v ∈ S, G.Adj v u).powersetCard ℓ := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hL_card⟩
      intro u hu
      have huM := hL_sub hu
      rw [Finset.mem_filter] at huM ⊢
      exact ⟨hM𝒰.1 huM.1, huM.2⟩
    have hLM : L ⊆ M := hL_sub.trans (Finset.filter_subset _ _)
    have hS_bad : S ∈ badSets := Finset.mem_filter.mpr ⟨hS, hlt⟩
    exact hMgood (Or.inr (Set.mem_biUnion hS_bad (Set.mem_biUnion hL_in hLM)))

end ClaimM

/-! ### Section 4: Common-Neighbor Subsets `R ⊆ B` for Small Sets `T ⊆ M` (Claim 2) -/

section ClaimR

/-- Claim 2 (`claim:R`): given `0 < ζ < 1 / 2`, `2 ≤ m`, `ℓ = ⌈2 * m / ζ⌉`, and `0 < ε` with
`12 * ε * ℓ ≤ ζ ^ 2`, for sufficiently large `n`, any `T ⊆ A` with `#T ≥ n ^ (3 * ε)` and
`#(N_G(u) ∩ B) ≥ n ^ (1 - 2 * ε)` for all `u ∈ T` admits `R ⊆ B` with `#R ≥ n ^ (1 - ζ ^ 2)`
and at least `ℓ` common neighbors in `T`. -/
theorem claim_R_common_neighbors (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1 / 2)
    (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε0 : 0 < ε)
    (hεζ : 12 * ε * (Nat.ceil (2 * (m : ℝ) / ζ) : ℝ) ≤ ζ ^ 2) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B T : Finset V),
      n₀ ≤ Fintype.card V →
      T ⊆ A →
      (Fintype.card V : ℝ) ^ (3 * ε) ≤ (T.card : ℝ) →
      (∀ u ∈ T, (Fintype.card V : ℝ) ^ (1 - 2 * ε) ≤ ((G.neighborFinset u ∩ B).card : ℝ)) →
      ∃ R ⊆ B,
        (Fintype.card V : ℝ) ^ (1 - ζ ^ 2) ≤ (R.card : ℝ) ∧
        Nat.ceil (2 * (m : ℝ) / ζ) ≤ (T.filter (fun u ↦ ∀ v ∈ R, G.Adj v u)).card := by
  let ℓ : ℕ := Nat.ceil (2 * (m : ℝ) / ζ)
  have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨n₁, _, hn₁⟩ := exists_nat_rpow_ge hε0 ((ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ + 1)
  refine ⟨max 1 n₁, ?_⟩
  intro V _ _ G _ A B T hn _ hT_lb hTdeg
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast ((le_max_left 1 n₁).trans hn)
  have hnn₁ : n₁ ≤ n := (le_max_right 1 n₁).trans hn
  have hrpow_eps : (ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ + 1 ≤ (n : ℝ) ^ ε := hn₁ n hnn₁
  let t : ℕ := Nat.ceil ((n : ℝ) ^ (3 * ε))
  have ht_le_T : t ≤ T.card := Nat.ceil_le.mpr hT_lb
  obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq ht_le_T
  have hT'_lb : (n : ℝ) ^ (3 * ε) ≤ (T'.card : ℝ) := by
    rw [hT'_card]
    exact Nat.le_ceil _
  have hT'_ub : (T'.card : ℝ) ≤ 2 * (n : ℝ) ^ (3 * ε) := by
    rw [hT'_card]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 * ε) := Real.one_le_rpow hn_ge_one (by linarith)
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le (3 * ε))
    linarith
  have hcount : ∑ u ∈ T', (G.neighborFinset u ∩ B).card =
      ∑ v ∈ B, (G.neighborFinset v ∩ T').card := by
    have hL : ∀ u : V, (G.neighborFinset u ∩ B).card =
        ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
    have hR : ∀ v : V, (G.neighborFinset v ∩ T').card =
        ∑ u ∈ T', if G.Adj u v then 1 else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [Finset.mem_inter, G.mem_neighborFinset, and_comm, G.adj_comm]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  have he_lb : (n : ℝ) ^ (1 + ε) ≤ ∑ u ∈ T', ((G.neighborFinset u ∩ B).card : ℝ) := by
    calc
      (n : ℝ) ^ (1 + ε)
          = (n : ℝ) ^ (3 * ε) * (n : ℝ) ^ (1 - 2 * ε) := by
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
      _ ≤ (T'.card : ℝ) * (n : ℝ) ^ (1 - 2 * ε) := by gcongr
      _ = ∑ _u ∈ T', (n : ℝ) ^ (1 - 2 * ε) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ T', ((G.neighborFinset u ∩ B).card : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ hTdeg u (hT'_sub hu)
  by_contra hno
  push Not at hno
  have hL_lt : ∀ L ∈ T'.powersetCard ℓ,
      ((B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card : ℝ) < (n : ℝ) ^ (1 - ζ ^ 2) := by
    intro L hL
    rw [Finset.mem_powersetCard] at hL
    by_contra hge
    rw [not_lt] at hge
    have h_card := hno (B.filter fun v ↦ ∀ u ∈ L, G.Adj v u) (Finset.filter_subset _ _) hge
    have hL_sub_f :
        L ⊆ T.filter (fun u ↦ ∀ v ∈ B.filter (fun v ↦ ∀ u ∈ L, G.Adj v u), G.Adj v u) := by
      intro u huL
      rw [Finset.mem_filter]
      refine ⟨hT'_sub (hL.1 huL), fun v hv ↦ ?_⟩
      exact (Finset.mem_filter.mp hv).2 u huL
    have hle :
        ℓ ≤ (T.filter fun u ↦ ∀ v ∈ B.filter (fun v ↦ ∀ u ∈ L, G.Adj v u), G.Adj v u).card := by
      rw [← hL.2]
      exact Finset.card_le_card hL_sub_f
    omega
  have hsum_nat : ∑ v ∈ B, (G.neighborFinset v ∩ T').card ≤
      B.card * (ℓ - 1) + ℓ * ∑ L ∈ T'.powersetCard ℓ,
        (B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card := by
    have hstep : ∀ v ∈ B, (G.neighborFinset v ∩ T').card ≤
        (ℓ - 1) + ℓ * ((T'.powersetCard ℓ).filter fun L ↦ ∀ u ∈ L, G.Adj v u).card := by
      intro v _
      have heq : (G.neighborFinset v ∩ T').powersetCard ℓ =
          (T'.powersetCard ℓ).filter fun L ↦ ∀ u ∈ L, G.Adj v u := by
        ext L
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hL_sub, hL_card⟩
          refine ⟨⟨hL_sub.trans Finset.inter_subset_right, hL_card⟩, fun u hu ↦ ?_⟩
          exact (G.mem_neighborFinset v u).mp (Finset.inter_subset_left (hL_sub hu))
        · rintro ⟨⟨hL_sub, hL_card⟩, hL_adj⟩
          refine ⟨fun u hu ↦ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr (hL_adj u hu),
            hL_sub hu⟩, hL_card⟩
      rw [← heq, Finset.card_powersetCard]
      exact nat_le_sub_add_mul_choose hℓ1
    have hdouble : ∑ v ∈ B, ((T'.powersetCard ℓ).filter fun L ↦ ∀ u ∈ L, G.Adj v u).card =
        ∑ L ∈ T'.powersetCard ℓ, (B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    calc
      ∑ v ∈ B, (G.neighborFinset v ∩ T').card
          ≤ ∑ _v ∈ B, ((ℓ - 1) + ℓ * 0) +
              ∑ v ∈ B, ℓ * ((T'.powersetCard ℓ).filter fun L ↦ ∀ u ∈ L, G.Adj v u).card := by
            simp only [mul_zero, add_zero, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun v hv ↦ hstep v hv
      _ = B.card * (ℓ - 1) +
            ℓ * ∑ v ∈ B, ((T'.powersetCard ℓ).filter fun L ↦ ∀ u ∈ L, G.Adj v u).card := by
            simp only [mul_zero, add_zero, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
      _ = B.card * (ℓ - 1) +
            ℓ * ∑ L ∈ T'.powersetCard ℓ, (B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card := by
            rw [hdouble]
  have he_ub : ∑ v ∈ B, ((G.neighborFinset v ∩ T').card : ℝ) < (n : ℝ) ^ (1 + ε) := by
    have hsum_real : ∑ v ∈ B, ((G.neighborFinset v ∩ T').card : ℝ) ≤
        (B.card : ℝ) * ((ℓ - 1 : ℕ) : ℝ) +
          (ℓ : ℝ) * ∑ L ∈ T'.powersetCard ℓ, ((B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card : ℝ) := by
      exact_mod_cast hsum_nat
    have hsum_L : ∑ L ∈ T'.powersetCard ℓ, ((B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card : ℝ) ≤
        ((T'.powersetCard ℓ).card : ℝ) * (n : ℝ) ^ (1 - ζ ^ 2) := by
      calc
        ∑ L ∈ T'.powersetCard ℓ, ((B.filter fun v ↦ ∀ u ∈ L, G.Adj v u).card : ℝ)
            ≤ ∑ _L ∈ T'.powersetCard ℓ, (n : ℝ) ^ (1 - ζ ^ 2) :=
              Finset.sum_le_sum fun L hL ↦ (hL_lt L hL).le
        _ = ((T'.powersetCard ℓ).card : ℝ) * (n : ℝ) ^ (1 - ζ ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hT'ℓ : ((T'.powersetCard ℓ).card : ℝ) ≤ (2 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ε * ℓ) := by
      calc
        ((T'.powersetCard ℓ).card : ℝ) = (T'.card.choose ℓ : ℝ) := by
              rw [Finset.card_powersetCard]
        _ ≤ ((T'.card ^ ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_pow T'.card ℓ
        _ = (T'.card : ℝ) ^ ℓ := by push_cast; rfl
        _ ≤ (2 * (n : ℝ) ^ (3 * ε)) ^ ℓ := by gcongr
        _ = (2 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ε * ℓ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 * ε)) ℓ, ← Real.rpow_mul hn_pos.le]
    have hpow_le_n : (n : ℝ) ^ (3 * ε * ℓ) * (n : ℝ) ^ (1 - ζ ^ 2) ≤ (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge_one ?_
      have h3εℓ : 3 * ε * (ℓ : ℝ) ≤ ζ ^ 2 := by
        have h12 : (12 * ε * (ℓ : ℝ)) ≤ ζ ^ 2 := hεζ
        have hnn : 0 ≤ ε * (ℓ : ℝ) := by positivity
        nlinarith
      linarith
    have hB_le : (B.card : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (ℓ : ℝ) := by
      have hB_n : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ B
      have hℓ_sub : ((ℓ - 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ 1
      gcongr
    have h2 : ∑ v ∈ B, ((G.neighborFinset v ∩ T').card : ℝ) ≤
        ((ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ) * (n : ℝ) := by
      calc
        ∑ v ∈ B, ((G.neighborFinset v ∩ T').card : ℝ)
            ≤ (B.card : ℝ) * ((ℓ - 1 : ℕ) : ℝ) +
                (ℓ : ℝ) * (((T'.powersetCard ℓ).card : ℝ) * (n : ℝ) ^ (1 - ζ ^ 2)) := by
              linarith [mul_le_mul_of_nonneg_left hsum_L (by positivity : (0 : ℝ) ≤ (ℓ : ℝ))]
        _ ≤ (n : ℝ) * (ℓ : ℝ) +
              (ℓ : ℝ) * ((2 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ε * ℓ) * (n : ℝ) ^ (1 - ζ ^ 2)) := by
              gcongr
        _ = (n : ℝ) * (ℓ : ℝ) +
              (ℓ : ℝ) * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ (3 * ε * ℓ) * (n : ℝ) ^ (1 - ζ ^ 2)) := by
              ring
        _ ≤ (n : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ * (n : ℝ) := by gcongr
        _ = ((ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ) * (n : ℝ) := by ring
    refine h2.trans_lt ?_
    have hlt : (ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ < (n : ℝ) ^ ε := by linarith
    calc
      ((ℓ : ℝ) + (ℓ : ℝ) * (2 : ℝ) ^ ℓ) * (n : ℝ)
          < (n : ℝ) ^ ε * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ (1 + ε) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]
            congr 1
            ring
  have hcount_real : ∑ u ∈ T', ((G.neighborFinset u ∩ B).card : ℝ) =
      ∑ v ∈ B, ((G.neighborFinset v ∩ T').card : ℝ) := by
    exact_mod_cast hcount
  linarith

end ClaimR

end Papers.arxiv_2605_11288

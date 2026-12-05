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

import Papers.arxiv_2605_11288.SwitchCases
import Papers.arxiv_2605_11288.SwitchClaim
import Papers.arxiv_2605_11288.SwitchConfigs

/-!
# $C_4$-Switches for $2$-Factors

Formalization of Lemma 11 (`lm:switch`, Section 5.3, `main.tex:999-1003`) of
Alberto Espuny Díaz, António Girão, Bertille Granet, and Gal Kronenberg,
*"On $2$-factors of Hamiltonian graphs"* (`arXiv:2605.11288`), inside
`namespace Papers.arxiv_2605_11288` under standard Lean axioms and the published
crossing/noncrossing pillars used by `SwitchClaim`:

* `Papers.arxiv_2605_11288.lm_switch`: any $n$-vertex graph $G$ admitting a $2$-factor $C$ with
  $\ell \le n^{1-\delta}$ cycles and $e(H_C) \ge n^{2-\eta}$ implanted $C_4$ pairs admits a
  $2$-factor with exactly $k$ cycles for every $\ell \le k \le n^{1-\delta}$ (provided $n$ is
  sufficiently large and $0 < \eta \le \eta_0(\delta)$).

## Main declarations

- `Papers.arxiv_2605_11288.lm_switch`

## Source correspondence

- `main.tex` (`arXiv:2605.11288`):
  - Section 5.3 (`sec:switches`, `main.tex:999-1356`): Lemma 11 (`lm:switch`).
-/

public section

namespace Papers.arxiv_2605_11288

open Set SimpleGraph

private lemma exists_nat_rpow_ge {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C ≤ (n : ℝ) ^ ε := by
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  have hM0 : 0 ≤ M := by linarith
  refine ⟨Nat.ceil (M ^ ε⁻¹), fun n hn ↦ ?_⟩
  have hle : M ^ ε⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM0 ε⁻¹) hle hε.le
  rw [← Real.rpow_mul hM0, inv_mul_cancel₀ hε.ne', Real.rpow_one] at hpow
  exact hCM.trans hpow

private lemma symmDiff_ncard_le_add {α : Type*} [Finite α] (A B C : Set α) :
    (symmDiff A C).ncard ≤ (symmDiff A B).ncard + (symmDiff B C).ncard := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    simp only [Set.mem_union, Set.mem_symmDiff] at hx ⊢
    rcases hx with ⟨hA, hnC⟩ | ⟨hC, hnA⟩
    · by_cases hB : x ∈ B
      · exact Or.inr (Or.inl ⟨hB, hnC⟩)
      · exact Or.inl (Or.inl ⟨hA, hB⟩)
    · by_cases hB : x ∈ B
      · exact Or.inl (Or.inr ⟨hB, hnA⟩)
      · exact Or.inr (Or.inr ⟨hC, hB⟩)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)

private lemma switch_step_of_config {V : Type*} [Finite V] {G C₁ : SimpleGraph V}
    (hC₁ : IsTwoFactor G C₁) {K K' : C₁.ConnectedComponent} {L L' : ℕ}
    (hL : 3 ≤ L) (hL' : 3 ≤ L') {x : Fin L → V} {y : Fin L' → V}
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (hx_range : Set.range x = K.supp) (hy_range : Set.range y = K'.supp)
    (hx_adj : ∀ t : Fin L, C₁.Adj (x t) (x ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hy_adj : ∀ t : Fin L', C₁.Adj (y t) (y ⟨(t.1 + 1) % L', Nat.mod_lt _ (by omega)⟩))
    (hcfg : SwitchConfiguration G K K' x y) :
    ∃ C₂ : SimpleGraph V,
      IsTwoFactor G C₂ ∧
      cycleCount C₂ = cycleCount C₁ + 1 ∧
      (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ 12 := by
  rcases hcfg with
    ⟨_, i, j, hij, hg1, hg2, h1, h2⟩ |
    ⟨_, h, i, j, m, hhi, hij, hjm, hg1, hg2, h1, h2, h3, h4⟩ |
    ⟨hKK', i₁, i₂, i₃, hi12, hi23, hi31, j₁, j₂, j₃, hj12, hj23, hr1, hr2, hr3⟩ |
    ⟨hKK', i₁, i₂, i₃, hi12, hi23, hi31, j₁, j₂, j₃, hj12, hj23, hb1, hb2, hb3⟩
  · obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
      case1_blue_same_cycle hC₁ hL hx_inj hx_range hx_adj hij hg1 hg2 h1 h2
    exact ⟨C₂, h2f, hcnt, hdiff.trans (by omega)⟩
  · obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
      case2_red_crossing_same_cycle hC₁ hL hx_inj hx_range hx_adj hhi hij hjm hg1 hg2 h1 h2 h3 h4
    exact ⟨C₂, h2f, hcnt, hdiff.trans (by omega)⟩
  · obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
      case3_red_monotone_two_cycles hC₁ hKK' hL hL' hx_inj hy_inj hx_range hy_range
        hx_adj hy_adj hi12 hi23 hi31 hj12 hj23 hr1.1 hr1.2 hr2.1 hr2.2 hr3.1 hr3.2
    exact ⟨C₂, h2f, hcnt, hdiff⟩
  · obtain ⟨C₂, h2f, hcnt, hdiff⟩ :=
      case4_blue_antimonotone_two_cycles hC₁ hKK' hL hL' hx_inj hy_inj hx_range hy_range
        hx_adj hy_adj hi12 hi23 hi31 hj12 hj23 hb1.1 hb1.2 hb2.1 hb2.2 hb3.1 hb3.2
    exact ⟨C₂, h2f, hcnt, hdiff⟩

/-- For any `δ ∈ (0, 1]`, sufficiently small `η > 0`, and sufficiently large `n`, any `n`-vertex
graph `G` having a `2`-factor `C` with `ℓ` cycles and at least `n ^ (2 - η)` implanted `C₄` pairs
also has a `2`-factor with exactly `k` cycles for every `ℓ ≤ k ≤ n ^ (1 - δ)`. -/
theorem lm_switch (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G C : SimpleGraph V) (ℓ k : ℕ),
        n₀ ≤ Fintype.card V →
        IsTwoFactor G C →
        cycleCount C = ℓ →
        (Fintype.card V : ℝ) ^ (2 - η) ≤ ((implantedC4Graph G C).edgeSet.ncard : ℝ) →
        ℓ ≤ k →
        (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) →
        HasTwoFactorWithCycles G k := by
  refine ⟨δ ^ 2 / 32, by positivity, ?_⟩
  intro η hη0 hη_le
  have hηδ : η < δ ^ 2 / 16 := by
    have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ0
    linarith
  obtain ⟨N₀, hclaim⟩ := claim_two_cycles δ η hδ0 hδ1 hη0 hηδ
  obtain ⟨M₀, _, hextract⟩ := extract_switch_config_of_claim_2cycles η hη0
  obtain ⟨N_M, hNM⟩ := exists_nat_rpow_ge (by positivity : 0 < δ / 2) (M₀ : ℝ)
  refine ⟨max 1 (max N₀ N_M), ?_⟩
  intro V _ G C ℓ k hn hC hℓ hHC hℓk hk_hi
  classical
  have hn1 : 1 ≤ Fintype.card V := (le_max_left 1 _).trans hn
  have hN₀ : N₀ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right 1 _).trans hn)
  have hNM_n : N_M ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_right 1 _).trans hn)
  have hM_pow : (M₀ : ℝ) ≤ (Fintype.card V : ℝ) ^ (δ / 2) := hNM (Fintype.card V) hNM_n
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hℓ1 : 1 ≤ ℓ := by
    rw [← hℓ]
    exact cycleCount_pos C
  have hind : ∀ d : ℕ, ℓ + d ≤ k →
      ∃ C₁ : SimpleGraph V,
        IsTwoFactor G C₁ ∧
        cycleCount C₁ = ℓ + d ∧
        (symmDiff C₁.edgeSet C.edgeSet).ncard ≤ 12 * d := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨C, hC, by simpa using hℓ, ?_⟩
      simp
    | succ d ih =>
      intro hd_le
      obtain ⟨C₁, hC₁, hcnt₁, hdiff₁⟩ := ih (by omega)
      have hm2 : 2 ≤ ℓ + (d + 1) := by omega
      have hm_hi : ((ℓ + (d + 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - δ) :=
        (by exact_mod_cast hd_le : ((ℓ + (d + 1) : ℕ) : ℝ) ≤ (k : ℝ)).trans hk_hi
      have hcnt₁' : cycleCount C₁ = ℓ + (d + 1) - 1 := by omega
      have hdiff₁' : (symmDiff C₁.edgeSet C.edgeSet).ncard ≤ 12 * (ℓ + (d + 1) - 1) := by
        omega
      obtain ⟨K, K', X, Y, hX, hY, hX_lo, hY_lo, hpair⟩ :=
        hclaim G C C₁ (ℓ + (d + 1)) hN₀ hC hHC hm2 hm_hi hC₁ hcnt₁' hdiff₁'
      have hX_M : M₀ ≤ X.ncard := by exact_mod_cast hM_pow.trans hX_lo
      have hY_M : M₀ ≤ Y.ncard := by exact_mod_cast hM_pow.trans hY_lo
      obtain ⟨hL, ⟨e⟩⟩ := exists_cycleGraph_iso_of_isRegularOfDegree_two hC₁.isRegularOfDegree K
      let x : Fin (Nat.card K.supp) → V := fun t ↦ (e t).1
      have hx_inj : Function.Injective x := cycleParam_injective_of_iso e
      have hx_range : Set.range x = K.supp := cycleParam_range_of_iso e
      have hx_adj : ∀ t : Fin (Nat.card K.supp),
          C₁.Adj (x t) (x ⟨(t.1 + 1) % Nat.card K.supp, Nat.mod_lt _ (by omega)⟩) :=
        cycleParam_adj_succ_of_iso hL e
      have hcfg_step :
          ∃ C₂ : SimpleGraph V,
            IsTwoFactor G C₂ ∧
            cycleCount C₂ = cycleCount C₁ + 1 ∧
            (symmDiff C₂.edgeSet C₁.edgeSet).ncard ≤ 12 := by
        by_cases hKK' : K = K'
        · have hy_range : Set.range x = K'.supp := hKK' ▸ hx_range
          have hcfg := hextract hC₁ hL hL hx_inj hx_inj hx_range hy_range hx_adj hx_adj
            hX hY hX_M hY_M hpair
          exact switch_step_of_config hC₁ hL hL hx_inj hx_inj hx_range hy_range
            hx_adj hx_adj hcfg
        · obtain ⟨hL', ⟨e'⟩⟩ :=
            exists_cycleGraph_iso_of_isRegularOfDegree_two hC₁.isRegularOfDegree K'
          let y : Fin (Nat.card K'.supp) → V := fun t ↦ (e' t).1
          have hy_inj : Function.Injective y := cycleParam_injective_of_iso e'
          have hy_range : Set.range y = K'.supp := cycleParam_range_of_iso e'
          have hy_adj : ∀ t : Fin (Nat.card K'.supp),
              C₁.Adj (y t) (y ⟨(t.1 + 1) % Nat.card K'.supp, Nat.mod_lt _ (by omega)⟩) :=
            cycleParam_adj_succ_of_iso hL' e'
          have hcfg := hextract hC₁ hL hL' hx_inj hy_inj hx_range hy_range hx_adj hy_adj
            hX hY hX_M hY_M hpair
          exact switch_step_of_config hC₁ hL hL' hx_inj hy_inj hx_range hy_range
            hx_adj hy_adj hcfg
      obtain ⟨C₂, hC₂, hcnt₂, hdiff₁₂⟩ := hcfg_step
      refine ⟨C₂, hC₂, by omega, ?_⟩
      have htri := symmDiff_ncard_le_add C₂.edgeSet C₁.edgeSet C.edgeSet
      omega
  obtain ⟨C₁, hC₁, hcnt₁, _⟩ := hind (k - ℓ) (by omega)
  exact ⟨C₁, hC₁, by omega⟩

end Papers.arxiv_2605_11288

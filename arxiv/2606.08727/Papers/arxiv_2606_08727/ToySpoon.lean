module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.CombinatorialSpoon
public import Papers.arxiv_2606_08727.Defs
public import Papers.arxiv_2606_08727.HatConstruction
public import Papers.arxiv_2606_08727.MainTheorem
public import Papers.arxiv_2606_08727.NeuralNetOps
public import Papers.arxiv_2606_08727.NeuralNets

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Toy SPOON Construction and Compositional vs. Riesz Rate Separation

Formalizes Section 4 of Elbrächter and Petersen (`arXiv:2606.08727`), constructing an explicit
family of `(μ, k(α - β))`-SPOONs in `L^2([0, 1])` from normalized iterated compositions of
multi-hat functions and establishing an arbitrarily large separation between ReLU compositional
approximation rates and Riesz dictionary approximation rates under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_08727.exists_almostOrthogonal_hatSet`: existence of superpolynomially large
  pairwise almost-orthogonal sets of compositional hat functions.
- `Papers.arxiv_2606_08727.toySpoonFamily`, `Papers.arxiv_2606_08727.isSpoon_toySpoonFamily`:
  the explicit `(μ, k(α - β))`-SPOON family `V(k, α, β, μ)`.
- `Papers.arxiv_2606_08727.nnApproxRate1D_toySpoonFamily_ge`,
  `Papers.arxiv_2606_08727.rieszApproxRate_toySpoonFamily_le`: compositional lower bound `μ / α`
  and Riesz upper bound `1 / 2 + μ / (k(α - β))`.
- `Papers.arxiv_2606_08727.tendsto_nnApproxRate1D_toySpoonFamily_sqrt`,
  `Papers.arxiv_2606_08727.tendsto_rieszApproxRate_toySpoonFamily_sqrt_bound`,
  `Papers.arxiv_2606_08727.limsup_rieszApproxRate_toySpoonFamily_sqrt_le`: asymptotic rate gap
  along `μ = √k` as `k → ∞`.
- `Papers.arxiv_2606_08727.compositionalRateClass`,
  `Papers.arxiv_2606_08727.rieszApproxRate_compositionalRateClass_le`: Riesz rate cap `1 / 2`
  on the union `C_{ρ, γ}` of all classes achieving ReLU rate at least `γ`.

## Source correspondence

- `arxiv_version.tex`, Section 4:
  - `\label{lem:WSet}`: `exists_almostOrthogonal_hatSet`.
  - Toy SPOON definition (`V(k, α, β, μ)`): `toySpoonFamily`, `isSpoon_toySpoonFamily`.
  - `\label{lem:toyspoon_rates}`: `nnApproxRate1D_toySpoonFamily_ge`,
    `rieszApproxRate_toySpoonFamily_le`.
  - Section 4 remarks (`μ = √k` and `C_{ρ, γ}`):
    `tendsto_nnApproxRate1D_toySpoonFamily_sqrt`,
    `tendsto_rieszApproxRate_toySpoonFamily_sqrt_bound`,
    `limsup_rieszApproxRate_toySpoonFamily_sqrt_le`, `compositionalRateClass`,
    `rieszApproxRate_compositionalRateClass_le`.
-/

namespace Papers.arxiv_2606_08727

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Finset NNReal RealInnerProductSpace

/-! ### 1. Almost-Orthogonal Compositional Hat Sets (`lem:WSet`) -/

private def finsetToMask {m : ℕ} (q : Finset (Fin m)) : Fin m → Bool :=
  fun i ↦ decide (i ∈ q)

private lemma finsetToMask_injective {m : ℕ} : Function.Injective (@finsetToMask m) := by
  intro q₁ q₂ h
  ext i
  have hi := congrFun h i
  simpa [finsetToMask] using hi

private lemma card_finsetToMask {m : ℕ} (q : Finset (Fin m)) :
    #{i : Fin m | finsetToMask q i} = q.card := by
  have hfilt : ({i : Fin m | finsetToMask q i} : Finset (Fin m)) = q := by
    ext i
    simp [finsetToMask]
  rw [hfilt]

private lemma card_finsetToMask_and {m : ℕ} (q₁ q₂ : Finset (Fin m)) :
    #{i : Fin m | finsetToMask q₁ i && finsetToMask q₂ i} = (q₁ ∩ q₂).card := by
  have hfilt : ({i : Fin m | finsetToMask q₁ i && finsetToMask q₂ i} : Finset (Fin m)) =
      q₁ ∩ q₂ := by
    ext i
    simp [finsetToMask, Bool.and_eq_true]
  rw [hfilt]

private lemma eventually_half_rpow_le_floor_pow {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * (m : ℝ) ^ ((k : ℝ) * α) ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let c : ℝ := (1 / 2 : ℝ) ^ (1 / (k : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_lt1 : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
  have hm_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 1 / (1 - c) ≤ (m : ℝ) ^ α :=
    hm_top.eventually (Filter.eventually_ge_atTop (1 / (1 - c)))
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h1_le : 1 ≤ (1 - c) * (m : ℝ) ^ α := by
    rwa [div_le_iff₀ h1c_pos, mul_comm] at hm
  have hc_mul_le : c * (m : ℝ) ^ α ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) := by
    have hfl : (m : ℝ) ^ α - 1 ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    linarith
  have hpow_le : (c * (m : ℝ) ^ α) ^ k ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hc_pos.le (Real.rpow_nonneg hm_pos.le α)) hc_mul_le k
  have hck : c ^ k = 1 / 2 := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hk_pos.ne',
      Real.rpow_one]
  have hmk : ((m : ℝ) ^ α) ^ k = (m : ℝ) ^ ((k : ℝ) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_comm]
  calc
    (1 / 2 : ℝ) * (m : ℝ) ^ ((k : ℝ) * α) = c ^ k * ((m : ℝ) ^ α) ^ k := by rw [hck, hmk]
    _ = (c * (m : ℝ) ^ α) ^ k := (mul_pow _ _ _).symm
    _ ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k := hpow_le

/-- Existence of superpolynomially large pairwise almost-orthogonal sets of compositional hat
functions. -/
theorem exists_almostOrthogonal_hatSet {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ Hset : Finset (Lp ℝ 2 unitIntervalMeasure),
      (∀ h ∈ Hset, ∃ a : Fin k → Fin m → Bool,
        (∀ j : Fin k, #{i : Fin m | a j i} = Nat.floor ((m : ℝ) ^ α)) ∧
        h = composedHatLp a) ∧
      (∀ h ∈ Hset, ∀ h' ∈ Hset, h ≠ h' →
        |⟪(‖h‖)⁻¹ • h, (‖h'‖)⁻¹ • h'⟫| ≤ 2 * (m : ℝ) ^ ((k : ℝ) * (β - α))) ∧
      (1 / (2 * (k : ℝ))) * (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) ≤ (Hset.card : ℝ) := by
  classical
  obtain ⟨m₁, hm₁_pos, hQ_pack⟩ := exists_packing_subset_Q hα hβ
  have hev_fl := eventually_half_rpow_le_floor_pow hk hα.1
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.mp hev_fl
  let m₀ : ℕ := max m₁ m₂
  refine ⟨m₀, le_trans hm₁_pos (le_max_left m₁ m₂), fun m hm ↦ ?_⟩
  have hm_ge1 : 1 ≤ m := le_trans (le_trans hm₁_pos (le_max_left m₁ m₂)) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_one_le : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_ge1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨Q, hQ_card_eq, hQ_inter, hQ_size⟩ := hQ_pack m (le_trans (le_max_left m₁ m₂) hm)
  have hfl_pow : (1 / 2 : ℝ) * (m : ℝ) ^ ((k : ℝ) * α) ≤
      (Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k :=
    hm₂ m (le_trans (le_max_right m₁ m₂) hm)
  have hfl_pos : 1 ≤ Nat.floor ((m : ℝ) ^ α) := by
    by_contra h0
    have hfl0 : Nat.floor ((m : ℝ) ^ α) = 0 := by omega
    have hpow0 : ((Nat.floor ((m : ℝ) ^ α) : ℝ)) ^ k = 0 := by
      rw [hfl0, Nat.cast_zero, zero_pow (by omega)]
    have hpos_lhs : 0 < (1 / 2 : ℝ) * (m : ℝ) ^ ((k : ℝ) * α) := by positivity
    linarith
  have hQ_nonempty : Q.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) :=
      Real.one_le_rpow hm_one_le (mul_nonneg (by linarith [hα.2]) (Real.rpow_nonneg hm_pos.le β))
    have h2 : (1 : ℝ) ≤ (Q.card : ℝ) := h1.trans hQ_size
    exact_mod_cast (show (0 : ℝ) < (Q.card : ℝ) by linarith)
  obtain ⟨Astar, hAstar_mem, hAstar_diff, hAstar_card⟩ :=
    exists_disjoint_coord_tuple_family Q hQ_nonempty hk
  let embed : (Fin k → Finset (Fin m)) → Lp ℝ 2 unitIntervalMeasure :=
    fun t ↦ composedHatLp (fun j ↦ finsetToMask (t j))
  have hembed_nonempty : ∀ t ∈ Astar, ∀ j : Fin k, ∃ i : Fin m, finsetToMask (t j) i = true := by
    intro t ht j
    have hcard_j : #{i : Fin m | finsetToMask (t j) i} = Nat.floor ((m : ℝ) ^ α) :=
      (card_finsetToMask (t j)).trans (hQ_card_eq (t j) (hAstar_mem t ht j))
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #{i : Fin m | finsetToMask (t j) i})
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hembed_inj : Set.InjOn embed (Astar : Set (Fin k → Finset (Fin m))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hmask_eq := composedHatLp_injective hk hm_ge1
      (hembed_nonempty t₁ ht₁) (hembed_nonempty t₂ ht₂) heq
    ext j : 1
    exact finsetToMask_injective (congrFun hmask_eq j)
  let Hset : Finset (Lp ℝ 2 unitIntervalMeasure) := Astar.image embed
  refine ⟨Hset, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
    refine ⟨fun j ↦ finsetToMask (t j), fun j ↦ ?_, rfl⟩
    exact (card_finsetToMask (t j)).trans (hQ_card_eq (t j) (hAstar_mem t ht j))
  · intro h hh h' hh' hne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hh'
    have htt' : t ≠ t' := fun h_eq ↦ hne (congrArg embed h_eq)
    have hcoord_ne : ∀ j : Fin k, t j ≠ t' j := hAstar_diff t ht t' ht' htt'
    let a : Fin k → Fin m → Bool := fun j ↦ finsetToMask (t j)
    let b : Fin k → Fin m → Bool := fun j ↦ finsetToMask (t' j)
    have ha_card : ∀ j : Fin k, (#{i : Fin m | a j i} : ℝ) = (Nat.floor ((m : ℝ) ^ α) : ℝ) :=
      fun j ↦ by
        exact_mod_cast (card_finsetToMask (t j)).trans (hQ_card_eq (t j) (hAstar_mem t ht j))
    have hb_card : ∀ j : Fin k, (#{i : Fin m | b j i} : ℝ) = (Nat.floor ((m : ℝ) ^ α) : ℝ) :=
      fun j ↦ by
        exact_mod_cast (card_finsetToMask (t' j)).trans (hQ_card_eq (t' j) (hAstar_mem t' ht' j))
    have hab_le : ∀ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ) ≤ (m : ℝ) ^ β := fun j ↦ by
      rw [card_finsetToMask_and]
      exact hQ_inter (t j) (hAstar_mem t ht j) (t' j) (hAstar_mem t' ht' j) (hcoord_ne j)
    have hnorm_inner :
        ⟪(‖composedHatLp a‖)⁻¹ • composedHatLp a, (‖composedHatLp b‖)⁻¹ • composedHatLp b⟫ =
          ⟪composedHatLp a, composedHatLp b⟫ / (‖composedHatLp a‖ * ‖composedHatLp b‖) := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, div_eq_inv_mul,
        mul_inv]
      ring
    rw [hnorm_inner, normalizedInner_composedHatLp hk hm_ge1
      (hembed_nonempty t ht) (hembed_nonempty t' ht')]
    have hnum_nonneg : 0 ≤ ∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnum_le : (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)) ≤
        (m : ℝ) ^ ((k : ℝ) * β) := by
      have hprod_le : (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)) ≤
          ∏ _j : Fin k, (m : ℝ) ^ β := by
        suffices h : ∀ s : Finset (Fin k),
            (∏ j ∈ s, (#{i : Fin m | a j i && b j i} : ℝ)) ≤ ∏ _j ∈ s, (m : ℝ) ^ β from
          h Finset.univ
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
          exact mul_le_mul (hab_le j) ih (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            (Real.rpow_nonneg hm_pos.le _)
      calc
        (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ))
            ≤ ∏ _j : Fin k, (m : ℝ) ^ β := hprod_le
        _ = ((m : ℝ) ^ β) ^ k := by simp
        _ = (m : ℝ) ^ ((k : ℝ) * β) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_comm]
    have hden_eq :
        Real.sqrt ((∏ j : Fin k, (#{i : Fin m | a j i} : ℝ)) *
          (∏ j : Fin k, (#{i : Fin m | b j i} : ℝ))) =
          (Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k := by
      simp_rw [ha_card, hb_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Real.sqrt_mul_self (pow_nonneg (Nat.cast_nonneg _) k)
    rw [hden_eq]
    have hden_pos : 0 < (1 / 2 : ℝ) * (m : ℝ) ^ ((k : ℝ) * α) := by positivity
    have hquot_nonneg : 0 ≤ (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)) /
        ((Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k) :=
      div_nonneg hnum_nonneg (pow_nonneg (Nat.cast_nonneg _) k)
    rw [abs_of_nonneg hquot_nonneg]
    calc
      (∏ j : Fin k, (#{i : Fin m | a j i && b j i} : ℝ)) /
          ((Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k)
          ≤ (m : ℝ) ^ ((k : ℝ) * β) / ((1 / 2 : ℝ) * (m : ℝ) ^ ((k : ℝ) * α)) :=
            div_le_div₀ (Real.rpow_nonneg hm_pos.le _) hnum_le hden_pos hfl_pow
      _ = 2 * ((m : ℝ) ^ ((k : ℝ) * β) * ((m : ℝ) ^ ((k : ℝ) * α))⁻¹) := by
            rw [div_eq_mul_inv, mul_inv, inv_div]
            ring
      _ = 2 * ((m : ℝ) ^ ((k : ℝ) * β) * (m : ℝ) ^ (-((k : ℝ) * α))) := by
            rw [Real.rpow_neg hm_pos.le]
      _ = 2 * (m : ℝ) ^ ((k : ℝ) * (β - α)) := by
            rw [← Real.rpow_add hm_pos]
            congr 2
            ring
  · have hHcard : Hset.card = Astar.card := Finset.card_image_of_injOn hembed_inj
    rw [hHcard]
    have hQ_le_real : (Q.card : ℝ) ≤ (Astar.card : ℝ) * (2 * (k : ℝ)) := by
      exact_mod_cast hAstar_card
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    calc
      (1 / (2 * (k : ℝ))) * (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β)
          ≤ (1 / (2 * (k : ℝ))) * (Q.card : ℝ) :=
            mul_le_mul_of_nonneg_left hQ_size (by positivity)
      _ = (Q.card : ℝ) / (2 * (k : ℝ)) := by ring
      _ ≤ (Astar.card : ℝ) := (div_le_iff₀ h2k_pos).mpr hQ_le_real

/-! ### 2. Toy SPOON Definition and `IsSpoon` Verification -/

private def toySpoonThreshold {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) : ℕ :=
  (exists_almostOrthogonal_hatSet hk hα hβ).choose

private lemma one_le_toySpoonThreshold {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) :
    1 ≤ toySpoonThreshold hk hα hβ :=
  (exists_almostOrthogonal_hatSet hk hα hβ).choose_spec.1

private def toySpoonHatSet {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α)
    {m : ℕ} (hm : toySpoonThreshold hk hα hβ ≤ m) : Finset (Lp ℝ 2 unitIntervalMeasure) :=
  ((exists_almostOrthogonal_hatSet hk hα hβ).choose_spec.2 m hm).choose

private lemma toySpoonHatSet_spec {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α)
    {m : ℕ} (hm : toySpoonThreshold hk hα hβ ≤ m) :
    (∀ h ∈ toySpoonHatSet hk hα hβ hm, ∃ a : Fin k → Fin m → Bool,
      (∀ j : Fin k, #{i : Fin m | a j i} = Nat.floor ((m : ℝ) ^ α)) ∧
      h = composedHatLp a) ∧
    (∀ h ∈ toySpoonHatSet hk hα hβ hm, ∀ h' ∈ toySpoonHatSet hk hα hβ hm, h ≠ h' →
      |⟪(‖h‖)⁻¹ • h, (‖h'‖)⁻¹ • h'⟫| ≤ 2 * (m : ℝ) ^ ((k : ℝ) * (β - α))) ∧
    (1 / (2 * (k : ℝ))) * (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) ≤
      ((toySpoonHatSet hk hα hβ hm).card : ℝ) :=
  ((exists_almostOrthogonal_hatSet hk hα hβ).choose_spec.2 m hm).choose_spec

/-- The explicit toy `(μ, k(α - β))`-SPOON family `V(k, α, β, μ)` in `L^2([0, 1])` constructed
by normalizing the almost-orthogonal compositional hat sets of `exists_almostOrthogonal_hatSet`. -/
def toySpoonFamily (k : ℕ) (hk : 1 ≤ k) {α β μ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) (_hμ : 0 < μ) :
    ℕ → Set (Lp ℝ 2 unitIntervalMeasure) :=
  fun m ↦ if hm : toySpoonThreshold hk hα hβ ≤ m then
    Set.image (fun h : Lp ℝ 2 unitIntervalMeasure ↦ ((m : ℝ) ^ (-μ) * (‖h‖)⁻¹) • h)
      (toySpoonHatSet hk hα hβ hm : Set (Lp ℝ 2 unitIntervalMeasure))
  else ∅

private lemma eventually_superpoly_growth {c α β : ℝ} (hc : 0 < c) (hα : α < 1 / 2)
    (hβ : 0 < β) :
    ∀ᶠ m : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((m : ℝ) ^ (β / 2)) ≤ c * (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) := by
  have hs2 : 0 < β / 2 := half_pos hβ
  have h12 : 0 < 1 / 2 - α := sub_pos.mpr hα
  have hm_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (β / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs2).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ Real.log (m : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  have hev_dom : ∀ᶠ m : ℕ in Filter.atTop,
      Real.log 2 + |Real.log c| ≤ (1 / 2 - α) * (m : ℝ) ^ (β / 2) :=
    ((Filter.Tendsto.const_mul_atTop h12 hm_top).eventually
      (Filter.eventually_ge_atTop (Real.log 2 + |Real.log c|)))
  filter_upwards [Filter.eventually_ge_atTop 1, hev_log, hev_dom] with m hm1 hlogm_ge1 hdom
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hm_b2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (β / 2) := Real.one_le_rpow hm_ge1 hs2.le
  have hmb_split : (m : ℝ) ^ β = (m : ℝ) ^ (β / 2) * (m : ℝ) ^ (β / 2) := by
    rw [← Real.rpow_add hm_pos]
    congr 1
    ring
  have hexp_le : Real.log 2 * (m : ℝ) ^ (β / 2) ≤
      Real.log c + (1 / 2 - α) * (m : ℝ) ^ β * Real.log (m : ℝ) := by
    have hlogc_neg : -|Real.log c| ≤ Real.log c := neg_abs_le (Real.log c)
    have h1 : (Real.log 2 + |Real.log c|) * (m : ℝ) ^ (β / 2) ≤
        ((1 / 2 - α) * (m : ℝ) ^ (β / 2)) * (m : ℝ) ^ (β / 2) :=
      mul_le_mul_of_nonneg_right hdom (by positivity)
    have h2 : ((1 / 2 - α) * (m : ℝ) ^ (β / 2)) * (m : ℝ) ^ (β / 2) ≤
        (1 / 2 - α) * (m : ℝ) ^ β * Real.log (m : ℝ) := by
      rw [mul_assoc, ← hmb_split]
      exact le_mul_of_one_le_right (by positivity) hlogm_ge1
    have h3 : |Real.log c| * 1 ≤ |Real.log c| * (m : ℝ) ^ (β / 2) :=
      mul_le_mul_of_nonneg_left hm_b2_ge1 (abs_nonneg _)
    nlinarith
  calc
    (2 : ℝ) ^ ((m : ℝ) ^ (β / 2)) = Real.exp (Real.log 2 * (m : ℝ) ^ (β / 2)) := by
          rw [Real.rpow_def_of_pos two_pos, mul_comm]
    _ ≤ Real.exp (Real.log c + (1 / 2 - α) * (m : ℝ) ^ β * Real.log (m : ℝ)) :=
          Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (Real.log c) * Real.exp ((1 / 2 - α) * (m : ℝ) ^ β * Real.log (m : ℝ)) :=
          Real.exp_add _ _
    _ = c * (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) := by
          rw [Real.exp_log hc]
          conv_rhs => rw [Real.rpow_def_of_pos hm_pos, mul_comm (Real.log (m : ℝ))]

private lemma toySpoonHatSet_floor_pos {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α)
    {m : ℕ} (hm : toySpoonThreshold hk hα hβ ≤ m) :
    1 ≤ Nat.floor ((m : ℝ) ^ α) := by
  have hm1 : 1 ≤ m := le_trans (one_le_toySpoonThreshold hk hα hβ) hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hma_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow hm_ge1 hα.1.le
  exact Nat.le_floor (by exact_mod_cast hma_ge1)

private lemma toySpoonHatSet_norm_pos {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α)
    {m : ℕ} (hm : toySpoonThreshold hk hα hβ ≤ m)
    {h : Lp ℝ 2 unitIntervalMeasure} (hh : h ∈ toySpoonHatSet hk hα hβ hm) :
    0 < ‖h‖ := by
  have hm1 : 1 ≤ m := le_trans (one_le_toySpoonThreshold hk hα hβ) hm
  have hfl_pos : 1 ≤ Nat.floor ((m : ℝ) ^ α) := toySpoonHatSet_floor_pos hk hα hβ hm
  obtain ⟨a, ha_card, rfl⟩ := (toySpoonHatSet_spec hk hα hβ hm).1 h hh
  refine norm_composedHatLp_pos hk hm1 fun j ↦ ?_
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [ha_card j]; omega)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma toySpoonHatSet_norm_eq {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α)
    {m : ℕ} (hm : toySpoonThreshold hk hα hβ ≤ m)
    {h : Lp ℝ 2 unitIntervalMeasure} (hh : h ∈ toySpoonHatSet hk hα hβ hm) :
    ‖h‖ = Real.sqrt (((Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k) / (3 * (m : ℝ) ^ k)) := by
  have hm1 : 1 ≤ m := le_trans (one_le_toySpoonThreshold hk hα hβ) hm
  obtain ⟨a, ha_card, rfl⟩ := (toySpoonHatSet_spec hk hα hβ hm).1 h hh
  rw [norm_composedHatLp hk hm1 a]
  congr 2
  have hterm : ∀ j : Fin k, (#{i : Fin m | a j i} : ℝ) = (Nat.floor ((m : ℝ) ^ α) : ℝ) :=
    fun j ↦ by exact_mod_cast ha_card j
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every element `v ∈ toySpoonFamily k hk hα hβ hμ m` has `L^2([0, 1])` norm `m ^ (-μ)`. -/
theorem norm_eq_of_mem_toySpoonFamily {k : ℕ} (hk : 1 ≤ k) {α β μ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) (hμ : 0 < μ)
    {m : ℕ} {v : Lp ℝ 2 unitIntervalMeasure} (hv : v ∈ toySpoonFamily k hk hα hβ hμ m) :
    ‖v‖ = (m : ℝ) ^ (-μ) := by
  dsimp [toySpoonFamily] at hv
  split_ifs at hv with hm_th
  · obtain ⟨h, hh, rfl⟩ := hv
    have hm1 : 1 ≤ m := le_trans (one_le_toySpoonThreshold hk hα hβ) hm_th
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hn_pos : 0 < ‖h‖ := toySpoonHatSet_norm_pos hk hα hβ hm_th hh
    have hm_rpow_pos : 0 < (m : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hm_pos _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hm_rpow_pos (inv_pos.mpr hn_pos)),
      mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
  · exact (Set.notMem_empty v hv).elim

/-- Verification that `toySpoonFamily k hk hα hβ hμ` is a `(μ, k(α - β))`-SPOON. -/
theorem isSpoon_toySpoonFamily (k : ℕ) (hk : 1 ≤ k) {α β μ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) (hμ : 0 < μ) :
    IsSpoon (toySpoonFamily k hk hα hβ hμ) μ ((k : ℝ) * (α - β)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hν_pos : 0 < (k : ℝ) * (α - β) := mul_pos hk_pos (sub_pos.mpr hβ.2)
  have hev_growth := eventually_superpoly_growth (c := 1 / (2 * (k : ℝ))) (by positivity) hα.2 hβ.1
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp hev_growth
  let m₀ : ℕ := max (toySpoonThreshold hk hα hβ) m₁
  refine ⟨hμ, hν_pos, 2, β / 2, two_pos, half_pos hβ.1, m₀,
    le_trans (one_le_toySpoonThreshold hk hα hβ) (le_max_left _ _), fun m hm ↦ ?_⟩
  have hm_th : toySpoonThreshold hk hα hβ ≤ m := le_trans (le_max_left _ _) hm
  have hm_m1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := le_trans (one_le_toySpoonThreshold hk hα hβ) hm_th
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let Hset := toySpoonHatSet hk hα hβ hm_th
  let scaleFn : Lp ℝ 2 unitIntervalMeasure → Lp ℝ 2 unitIntervalMeasure :=
    fun h ↦ ((m : ℝ) ^ (-μ) * (‖h‖)⁻¹) • h
  have hV_eq : toySpoonFamily k hk hα hβ hμ m =
      Set.image scaleFn (Hset : Set (Lp ℝ 2 unitIntervalMeasure)) := by
    dsimp [toySpoonFamily]
    exact dite_eq_left hm_th
  have hscale_inj : Set.InjOn scaleFn (Hset : Set (Lp ℝ 2 unitIntervalMeasure)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have hn₁ : 0 < ‖h₁‖ := toySpoonHatSet_norm_pos hk hα hβ hm_th hh₁
    have hn_eq : ‖h₁‖ = ‖h₂‖ :=
      (toySpoonHatSet_norm_eq hk hα hβ hm_th hh₁).trans
        (toySpoonHatSet_norm_eq hk hα hβ hm_th hh₂).symm
    have hcoeff_ne : (m : ℝ) ^ (-μ) * (‖h₁‖)⁻¹ ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos hm_pos _).ne' (inv_ne_zero hn₁.ne')
    have heq' : ((m : ℝ) ^ (-μ) * (‖h₁‖)⁻¹) • h₁ = ((m : ℝ) ^ (-μ) * (‖h₁‖)⁻¹) • h₂ := by
      simpa [scaleFn, hn_eq] using heq
    exact smul_right_injective _ hcoeff_ne heq'
  refine ⟨?_, fun v hv ↦ norm_eq_of_mem_toySpoonFamily hk hα hβ hμ hv, ?_⟩
  · refine ⟨Hset.image scaleFn, ?_, ?_⟩
    · rw [hV_eq, Finset.coe_image]
    · rw [Finset.card_image_of_injOn hscale_inj]
      exact (hm₁ m hm_m1).trans (toySpoonHatSet_spec hk hα hβ hm_th).2.2
  · intro v hv v' hv' hvne
    rw [hV_eq] at hv hv'
    obtain ⟨h, hh, rfl⟩ := hv
    obtain ⟨h', hh', rfl⟩ := hv'
    have hhne : h ≠ h' := fun heq ↦ hvne (congrArg scaleFn heq)
    have hn_pos : 0 < ‖h‖ := toySpoonHatSet_norm_pos hk hα hβ hm_th hh
    have hn'_pos : 0 < ‖h'‖ := toySpoonHatSet_norm_pos hk hα hβ hm_th hh'
    have hm_rpow_pos : 0 < (m : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hm_pos _
    have hnorm_v : ‖scaleFn h‖ = (m : ℝ) ^ (-μ) := by
      dsimp [scaleFn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hm_rpow_pos (inv_pos.mpr hn_pos)),
        mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
    have hnorm_v' : ‖scaleFn h'‖ = (m : ℝ) ^ (-μ) := by
      dsimp [scaleFn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hm_rpow_pos (inv_pos.mpr hn'_pos)),
        mul_assoc, inv_mul_cancel₀ hn'_pos.ne', mul_one]
    have hunit_v : (‖scaleFn h‖)⁻¹ • scaleFn h = (‖h‖)⁻¹ • h := by
      rw [hnorm_v]
      dsimp [scaleFn]
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hm_rpow_pos.ne', one_mul]
    have hunit_v' : (‖scaleFn h'‖)⁻¹ • scaleFn h' = (‖h'‖)⁻¹ • h' := by
      rw [hnorm_v']
      dsimp [scaleFn]
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hm_rpow_pos.ne', one_mul]
    rw [hunit_v, hunit_v', show -((k : ℝ) * (α - β)) = (k : ℝ) * (β - α) by ring]
    exact (toySpoonHatSet_spec hk hα hβ hm_th).2.1 h hh h' hh' hhne

/-! ### 3. Compositional vs. Riesz Approximation Rates (`lem:toyspoon_rates`) -/

private lemma composedHatLp_inv_norm_le_sqrt_three_pow {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {α : ℝ} (hfl_pos : 1 ≤ Nat.floor ((m : ℝ) ^ α))
    {a : Fin k → Fin m → Bool}
    (ha_card : ∀ j : Fin k, #{i : Fin m | a j i} = Nat.floor ((m : ℝ) ^ α)) :
    (‖composedHatLp a‖)⁻¹ ≤ Real.sqrt 3 * (m : ℝ) ^ ((k : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnorm_eq : ‖composedHatLp a‖ =
      Real.sqrt (((Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k) / (3 * (m : ℝ) ^ k)) := by
    rw [norm_composedHatLp hk hm a]
    congr 2
    have hterm : ∀ j : Fin k, (#{i : Fin m | a j i} : ℝ) = (Nat.floor ((m : ℝ) ^ α) : ℝ) :=
      fun j ↦ by exact_mod_cast ha_card j
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfl_ge1 : (1 : ℝ) ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) := Nat.one_le_cast.mpr hfl_pos
  have hpow_ge1 : (1 : ℝ) ≤ (Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k := one_le_pow₀ hfl_ge1
  have hsq_ge : 1 / (3 * (m : ℝ) ^ k) ≤
      ((Nat.floor ((m : ℝ) ^ α) : ℝ) ^ k) / (3 * (m : ℝ) ^ k) :=
    div_le_div_of_nonneg_right hpow_ge1 (by positivity)
  have hsqrt_ge : Real.sqrt (1 / (3 * (m : ℝ) ^ k)) ≤ ‖composedHatLp a‖ := by
    rw [hnorm_eq]
    exact Real.sqrt_le_sqrt hsq_ge
  have hsqrt_pos : 0 < Real.sqrt (1 / (3 * (m : ℝ) ^ k)) := Real.sqrt_pos.mpr (by positivity)
  calc
    (‖composedHatLp a‖)⁻¹ ≤ (Real.sqrt (1 / (3 * (m : ℝ) ^ k)))⁻¹ :=
          inv_anti₀ hsqrt_pos hsqrt_ge
    _ = Real.sqrt (3 * (m : ℝ) ^ k) := by rw [← Real.sqrt_inv, one_div, inv_inv]
    _ = Real.sqrt 3 * Real.sqrt ((m : ℝ) ^ k) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 3 * (m : ℝ) ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_natCast (m : ℝ) k, Real.sqrt_eq_rpow ((m : ℝ) ^ (k : ℝ)),
            ← Real.rpow_mul hm_pos.le]
          congr 2
          ring

private lemma toLp_reluScale_composedHatNet {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (c : ℝ)
    (a : Fin k → Fin m → Bool) :
    MemLp.toLp ((reluScale c (composedHatNet hm hk a)).realizeScalar Real.relu)
      (memLp_continuous_unitInterval
        ((reluScale c (composedHatNet hm hk a)).realizeScalar_continuous Real.continuous_relu)) =
      c • composedHatLp a := by
  rw [Lp.ext_iff]
  have h1 := MemLp.coeFn_toLp (memLp_continuous_unitInterval
    ((reluScale c (composedHatNet hm hk a)).realizeScalar_continuous Real.continuous_relu))
  have h2 := Lp.coeFn_smul c (composedHatLp a)
  have h3 := coeFn_composedHatLp a
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, NeuralNet.realizeScalar_def, reluScale_realize,
    Pi.smul_apply, smul_eq_mul, ← NeuralNet.realizeScalar_def, composedHatNet_realizeScalar]

/-- Lower bound `\gamma^{\cN}_\rho(V(k, \alpha, \beta, \mu)) \geq \mu / \alpha` on the ReLU
neural network approximation rate of the toy SPOON. -/
theorem nnApproxRate1D_toySpoonFamily_ge (k : ℕ) (hk : 1 ≤ k) {α β μ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) (hμ : 0 < μ) :
    ((μ / α : ℝ) : EReal) ≤
      nnApproxRate1D Real.relu Real.continuous_relu
        (spoonUnion (toySpoonFamily k hk hα hβ hμ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let Ck : ℝ := (2 ^ k * 9 * k : ℕ)
  have hCk_pos : 0 < Ck := by
    dsimp [Ck]
    positivity
  let s : ℝ := (k : ℝ) / 2 + 1
  have hs_pos : 0 < s := by positivity
  let Cw : ℝ := 4 * max 1 (Real.sqrt 3) * (Ck⁻¹) ^ (s / α)
  have hCw_nonneg : 0 ≤ Cw := by positivity
  obtain ⟨πw, hπw_poly, hπw_bound⟩ :=
    IsNonnegPoly.exists_ge_rpow hCw_nonneg (div_nonneg hs_pos.le hα.1.le)
  let πd : Polynomial ℝ := Polynomial.C (2 * (k : ℝ)) * Polynomial.X ^ 1
  have hπd_poly : IsNonnegPoly πd :=
    (isNonnegPoly_C (by positivity)).mul (isNonnegPoly_X_pow 1)
  let π : Polynomial ℝ := πd + πw
  have hπ_poly : IsNonnegPoly π := hπd_poly.add hπw_poly
  let C₀ : ℝ := Ck ^ (μ / α)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos hCk_pos _
  refine le_nnApproxRate1D_of_eventually Real.continuous_relu hπ_poly (div_pos hμ hα.1) hC₀_pos ?_
  have hev_log : ∀ᶠ M : ℕ in Filter.atTop, 1 ≤ Real.log (M : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 1)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_log] with M hM1 hlogM_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hπd_eval : πd.eval (Real.log (M : ℝ)) = 2 * (k : ℝ) * Real.log (M : ℝ) := by
    simp [πd]
  have hπ_log_ge : 2 * (k : ℝ) ≤ π.eval (Real.log (M : ℝ)) := by
    rw [Polynomial.eval_add, hπd_eval]
    have h1 : 2 * (k : ℝ) ≤ 2 * (k : ℝ) * Real.log (M : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlogM_ge1
    have h2 : 0 ≤ πw.eval (Real.log (M : ℝ)) := hπw_poly.eval_nonneg (zero_le_one.trans hlogM_ge1)
    linarith
  have hπ_M_ge : πw.eval (M : ℝ) ≤ π.eval (M : ℝ) := by
    rw [Polynomial.eval_add]
    have h2 : 0 ≤ πd.eval (M : ℝ) := hπd_poly.eval_nonneg hM_pos.le
    linarith
  have hzero_mem : (0 : Lp ℝ 2 unitIntervalMeasure) ∈
      nnApproxScheme1D Real.relu Real.continuous_relu π M := by
    refine ⟨zeroNet 1 1, ?_, ?_, ?_, ?_⟩
    · rw [zeroNet_connectivity]; exact Nat.zero_le M
    · rw [zeroNet_depth, Nat.cast_one]
      have h2k : (1 : ℝ) ≤ 2 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        linarith
      exact h2k.trans hπ_log_ge
    · rw [zeroNet_weightBound]
      exact hπ_poly.eval_nonneg hM_pos.le
    · rw [Lp.ext_iff]
      have h1 := MemLp.coeFn_toLp (memLp_continuous_unitInterval
        ((zeroNet 1 1).realizeScalar_continuous Real.continuous_relu))
      have h2 := Lp.coeFn_zero ℝ 2 unitIntervalMeasure
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2, Pi.zero_apply, NeuralNet.realizeScalar_def, zeroNet_realize, Pi.zero_apply]
  refine iSup₂_le fun v hv ↦ ?_
  rw [mem_spoonUnion] at hv
  obtain ⟨m, hvm⟩ := hv
  by_cases hm_th : toySpoonThreshold hk hα hβ ≤ m
  · have hm1 : 1 ≤ m := le_trans (one_le_toySpoonThreshold hk hα hβ) hm_th
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    dsimp [toySpoonFamily] at hvm
    rw [dite_eq_left hm_th] at hvm
    obtain ⟨h, hh, rfl⟩ := hvm
    let c_h : ℝ := (m : ℝ) ^ (-μ) * (‖h‖)⁻¹
    have hn_pos : 0 < ‖h‖ := toySpoonHatSet_norm_pos hk hα hβ hm_th hh
    have hc_pos : 0 < c_h := mul_pos (Real.rpow_pos_of_pos hm_pos _) (inv_pos.mpr hn_pos)
    by_cases hm_small : (m : ℝ) ≤ ((M : ℝ) / Ck) ^ (1 / α)
    · have hfl_pos : 1 ≤ Nat.floor ((m : ℝ) ^ α) := toySpoonHatSet_floor_pos hk hα hβ hm_th
      obtain ⟨a, ha_card, rfl⟩ := (toySpoonHatSet_spec hk hα hβ hm_th).1 h hh
      let Θ : NeuralNet 1 1 := reluScale c_h (composedHatNet hm1 hk a)
      have hconn_real : (Θ.connectivity : ℝ) ≤ (M : ℝ) := by
        have hconn_nat : Θ.connectivity ≤ 2 ^ k * 9 * (k * Nat.floor ((m : ℝ) ^ α)) := by
          calc
            Θ.connectivity ≤ (composedHatNet hm1 hk a).connectivity :=
                  reluScale_connectivity_le c_h _
            _ ≤ 2 ^ k * 9 * (∑ j : Fin k, #{i : Fin m | a j i}) :=
                  composedHatNet_connectivity_le hm1 hk a
            _ = 2 ^ k * 9 * (k * Nat.floor ((m : ℝ) ^ α)) := by
                  simp_rw [ha_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul]
        have hfl_le : (Nat.floor ((m : ℝ) ^ α) : ℝ) ≤ (m : ℝ) ^ α :=
          Nat.floor_le (Real.rpow_nonneg hm_pos.le α)
        have hm_pow_le : (m : ℝ) ^ α ≤ (M : ℝ) / Ck := by
          calc
            (m : ℝ) ^ α ≤ (((M : ℝ) / Ck) ^ (1 / α)) ^ α :=
                  Real.rpow_le_rpow hm_pos.le hm_small hα.1.le
            _ = (M : ℝ) / Ck := by
                  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one]
        calc
          (Θ.connectivity : ℝ) ≤ ((2 ^ k * 9 * (k * Nat.floor ((m : ℝ) ^ α)) : ℕ) : ℝ) := by
                exact_mod_cast hconn_nat
          _ = Ck * (Nat.floor ((m : ℝ) ^ α) : ℝ) := by
                dsimp [Ck]; push_cast; ring
          _ ≤ Ck * ((m : ℝ) ^ α) := mul_le_mul_of_nonneg_left hfl_le hCk_pos.le
          _ ≤ Ck * ((M : ℝ) / Ck) := mul_le_mul_of_nonneg_left hm_pow_le hCk_pos.le
          _ = (M : ℝ) := mul_div_cancel₀ _ hCk_pos.ne'
      have hweight_le : Θ.weightBound ≤ π.eval (M : ℝ) := by
        have hinv_le : (‖composedHatLp a‖)⁻¹ ≤ Real.sqrt 3 * (m : ℝ) ^ ((k : ℝ) / 2) :=
          composedHatLp_inv_norm_le_sqrt_three_pow hk hm1 hfl_pos ha_card
        have hm_neg_mu_le1 : (m : ℝ) ^ (-μ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
        have hc_le : c_h ≤ Real.sqrt 3 * (m : ℝ) ^ ((k : ℝ) / 2) := by
          calc
            c_h = (m : ℝ) ^ (-μ) * (‖composedHatLp a‖)⁻¹ := rfl
            _ ≤ 1 * (Real.sqrt 3 * (m : ℝ) ^ ((k : ℝ) / 2)) :=
                  mul_le_mul hm_neg_mu_le1 hinv_le (inv_nonneg.mpr hn_pos.le) zero_le_one
            _ = Real.sqrt 3 * (m : ℝ) ^ ((k : ℝ) / 2) := one_mul _
        have hmk2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 2) :=
          Real.one_le_rpow hm_ge1 (by positivity)
        have hmax1 : max 1 |c_h| ≤ max 1 (Real.sqrt 3) * (m : ℝ) ^ ((k : ℝ) / 2) := by
          rw [abs_of_pos hc_pos]
          refine max_le ?_ ?_
          · calc
              (1 : ℝ) = 1 * 1 := (mul_one 1).symm
              _ ≤ max 1 (Real.sqrt 3) * (m : ℝ) ^ ((k : ℝ) / 2) :=
                    mul_le_mul (le_max_left _ _) hmk2_ge1 zero_le_one (by positivity)
          · exact hc_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        have hmax4 : max 4 (m : ℝ) ≤ 4 * (m : ℝ) :=
          max_le (by linarith) (by linarith)
        have hwb_m : Θ.weightBound ≤ (4 * max 1 (Real.sqrt 3)) * (m : ℝ) ^ s := by
          calc
            Θ.weightBound ≤ max 1 |c_h| * (composedHatNet hm1 hk a).weightBound :=
                  reluScale_weightBound_le c_h _
            _ ≤ (max 1 (Real.sqrt 3) * (m : ℝ) ^ ((k : ℝ) / 2)) * (4 * (m : ℝ)) :=
                  mul_le_mul hmax1 ((composedHatNet_weightBound_le hm1 hk a).trans hmax4)
                    (NeuralNet.weightBound_nonneg _) (by positivity)
            _ = (4 * max 1 (Real.sqrt 3)) * ((m : ℝ) ^ ((k : ℝ) / 2) * (m : ℝ) ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
            _ = (4 * max 1 (Real.sqrt 3)) * (m : ℝ) ^ s := by
                  rw [← Real.rpow_add hm_pos]
        have hms_le : (m : ℝ) ^ s ≤ (Ck⁻¹) ^ (s / α) * (M : ℝ) ^ (s / α) := by
          calc
            (m : ℝ) ^ s ≤ (((M : ℝ) / Ck) ^ (1 / α)) ^ s :=
                  Real.rpow_le_rpow hm_pos.le hm_small hs_pos.le
            _ = ((M : ℝ) / Ck) ^ (s / α) := by
                  rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
            _ = (Ck⁻¹ * (M : ℝ)) ^ (s / α) := by rw [div_eq_mul_inv, mul_comm]
            _ = (Ck⁻¹) ^ (s / α) * (M : ℝ) ^ (s / α) :=
                  Real.mul_rpow (by positivity) hM_pos.le
        calc
          Θ.weightBound ≤ (4 * max 1 (Real.sqrt 3)) * (m : ℝ) ^ s := hwb_m
          _ ≤ (4 * max 1 (Real.sqrt 3)) * ((Ck⁻¹) ^ (s / α) * (M : ℝ) ^ (s / α)) :=
                mul_le_mul_of_nonneg_left hms_le (by positivity)
          _ = Cw * (M : ℝ) ^ (s / α) := by dsimp [Cw]; ring
          _ ≤ πw.eval (M : ℝ) := hπw_bound (M : ℝ) hM_pos.le
          _ ≤ π.eval (M : ℝ) := hπ_M_ge
      have hmem : c_h • composedHatLp a ∈
          nnApproxScheme1D Real.relu Real.continuous_relu π M := by
        refine ⟨Θ, ?_, ?_, hweight_le, (toLp_reluScale_composedHatNet hm1 hk c_h a).symm⟩
        · exact_mod_cast hconn_real
        · dsimp [Θ]
          rw [composedHatNet_depth]
          have hd : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
          rw [hd]
          exact hπ_log_ge
      rw [Metric.infEDist_zero_of_mem hmem]
      exact zero_le
    · push Not at hm_small
      have h_base_pos : 0 < ((M : ℝ) / Ck) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
      have h_rpow_le : (m : ℝ) ^ (-μ) ≤ C₀ * (M : ℝ) ^ (-(μ / α)) := by
        calc
          (m : ℝ) ^ (-μ) ≤ (((M : ℝ) / Ck) ^ (1 / α)) ^ (-μ) :=
                Real.rpow_le_rpow_of_nonpos h_base_pos hm_small.le (by linarith)
          _ = ((M : ℝ) / Ck) ^ (-(μ / α)) := by
                rw [← Real.rpow_mul (by positivity)]
                congr 1
                ring
          _ = (Ck⁻¹ * (M : ℝ)) ^ (-(μ / α)) := by rw [div_eq_mul_inv, mul_comm]
          _ = (Ck⁻¹) ^ (-(μ / α)) * (M : ℝ) ^ (-(μ / α)) :=
                Real.mul_rpow (by positivity) hM_pos.le
          _ = C₀ * (M : ℝ) ^ (-(μ / α)) := by
                rw [Real.inv_rpow hCk_pos.le, Real.rpow_neg (by positivity), inv_inv]
      have hnorm_v : ‖c_h • h‖ ≤ C₀ * (M : ℝ) ^ (-(μ / α)) := by
        dsimp [c_h]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hm_pos _)
          (inv_pos.mpr hn_pos)), mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
        exact h_rpow_le
      calc
        Metric.infEDist (c_h • h) (nnApproxScheme1D Real.relu Real.continuous_relu π M)
            ≤ edist (c_h • h) 0 := Metric.infEDist_le_edist_of_mem hzero_mem
        _ = ENNReal.ofReal ‖c_h • h‖ := by rw [edist_dist, dist_zero_right]
        _ ≤ ENNReal.ofReal (C₀ * (M : ℝ) ^ (-(μ / α))) := ENNReal.ofReal_le_ofReal hnorm_v
  · dsimp [toySpoonFamily] at hvm
    rw [dite_eq_right hm_th] at hvm
    exact (Set.notMem_empty v hvm).elim

/-- Upper bound `\Rgamma(V(k, \alpha, \beta, \mu)) \leq 1 / 2 + \mu / (k(\alpha - \beta))` on
the Riesz approximation rate of the toy SPOON. -/
theorem rieszApproxRate_toySpoonFamily_le (k : ℕ) (hk : 1 ≤ k) {α β μ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) (hμ : 0 < μ) :
    rieszApproxRate (spoonUnion (toySpoonFamily k hk hα hβ hμ)) ≤
      ((1 / 2 + μ / ((k : ℝ) * (α - β)) : ℝ) : EReal) :=
  rieszApproxRate_le_of_isSpoon (isSpoon_toySpoonFamily k hk hα hβ hμ) subset_rfl

/-! ### 4. Rate Separation Remarks (`μ = √k` and `C_{ρ, γ}`) -/

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ)) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((1 / 2 : ℝ))) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  simpa [Real.sqrt_eq_rpow] using h1

/-- Along `μ = √k`, the ReLU neural network approximation rate of `V(k, α, β, √k)` diverges to
`⊤` as `k → ∞` (`arxiv_version.tex`, Section 4 remark). -/
theorem tendsto_nnApproxRate1D_toySpoonFamily_sqrt {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) :
    Filter.Tendsto
      (fun k : ℕ ↦ if hk : 1 ≤ k then
        nnApproxRate1D Real.relu Real.continuous_relu
          (spoonUnion (toySpoonFamily k hk hα hβ
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))))
      else ⊤)
      Filter.atTop (nhds ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro B
  have hsqrt_top : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) / α) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hα.1 tendsto_sqrt_natCast_atTop
  filter_upwards [Filter.eventually_ge_atTop 1,
    hsqrt_top.eventually (Filter.eventually_gt_atTop B)] with k hk hBk
  rw [dite_eq_left hk]
  exact (EReal.coe_lt_coe_iff.mpr hBk).trans_le
    (nnApproxRate1D_toySpoonFamily_ge k hk hα hβ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)))

/-- Along `μ = √k`, the Riesz upper bound `1 / 2 + √k / (k(α - β))` converges to `1 / 2` as
`k → ∞` (`arxiv_version.tex`, Section 4 remark). -/
theorem tendsto_rieszApproxRate_toySpoonFamily_sqrt_bound {α β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) α) :
    Filter.Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) + Real.sqrt (k : ℝ) / ((k : ℝ) * (α - β)))
      Filter.atTop (nhds (1 / 2)) := by
  have hab : 0 < α - β := sub_pos.mpr hβ.2
  have hinv_zero : Filter.Tendsto (fun k : ℕ ↦ (Real.sqrt (k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have hterm_zero : Filter.Tendsto
      (fun k : ℕ ↦ (1 / (α - β)) * (Real.sqrt (k : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using hinv_zero.const_mul (1 / (α - β))
  have hsum : Filter.Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) + (1 / (α - β)) * (Real.sqrt (k : ℝ))⁻¹)
      Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add hterm_zero
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hk_sq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
    (Real.mul_self_sqrt hk_nonneg).symm
  congr 1
  conv_rhs => arg 2; arg 1; rw [hk_sq]
  conv_rhs => rw [div_eq_mul_inv, mul_inv, mul_inv]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, one_div_mul_eq_div,
    div_eq_mul_inv, mul_comm]

/-- Along `μ = √k`, the `limsup` of the Riesz approximation rate of `V(k, α, β, √k)` is at most
`1 / 2` (`arxiv_version.tex`, Section 4 remark). -/
theorem limsup_rieszApproxRate_toySpoonFamily_sqrt_le {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) α) :
    Filter.limsup
      (fun k : ℕ ↦ if hk : 1 ≤ k then
        rieszApproxRate
          (spoonUnion (toySpoonFamily k hk hα hβ
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))))
      else ⊥)
      Filter.atTop ≤ ((1 / 2 : ℝ) : EReal) := by
  by_contra! hgt
  set L : EReal := Filter.limsup
    (fun k : ℕ ↦ if hk : 1 ≤ k then
      rieszApproxRate
        (spoonUnion (toySpoonFamily k hk hα hβ
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))))
    else ⊥) Filter.atTop
  have hbound : ∀ r : ℝ, 1 / 2 < r → L ≤ (r : EReal) := by
    intro r hr
    have hlim := tendsto_rieszApproxRate_toySpoonFamily_sqrt_bound hβ
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      hlim.eventually (Iic_mem_nhds hr)] with k hk hkr
    rw [dite_eq_left hk]
    exact (rieszApproxRate_toySpoonFamily_le k hk hα hβ
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))).trans (EReal.coe_le_coe_iff.mpr hkr)
  cases hL : L using EReal.rec with
  | bot => rw [hL] at hgt; exact not_lt_bot hgt
  | top =>
    have h1 := hbound 1 (by norm_num)
    rw [hL] at h1
    exact not_lt_of_ge h1 (EReal.coe_lt_top 1)
  | coe s =>
    rw [hL] at hgt
    have hs : 1 / 2 < s := EReal.coe_lt_coe_iff.mp hgt
    have h1 := hbound ((1 / 2 + s) / 2) (by linarith)
    rw [hL] at h1
    have h2 : s ≤ (1 / 2 + s) / 2 := EReal.coe_le_coe_iff.mp h1
    linarith

/-- The union `\cC_{ρ, γ}` of all subsets `C ⊆ L^2([0, 1])` whose `ρ`-neural network
approximation rate is at least `γ` (`arxiv_version.tex`, Section 4). -/
@[expose] def compositionalRateClass (ρ : ℝ → ℝ) (hρ : Continuous ρ) (γ : ℝ) :
    Set (Lp ℝ 2 unitIntervalMeasure) :=
  ⋃ (C : Set (Lp ℝ 2 unitIntervalMeasure)) (_ : (γ : EReal) ≤ nnApproxRate1D ρ hρ C), C

/-- Definitional equation for `compositionalRateClass`. -/
theorem compositionalRateClass_def (ρ : ℝ → ℝ) (hρ : Continuous ρ) (γ : ℝ) :
    compositionalRateClass ρ hρ γ =
      ⋃ (C : Set (Lp ℝ 2 unitIntervalMeasure)) (_ : (γ : EReal) ≤ nnApproxRate1D ρ hρ C), C :=
  rfl

/-- Membership characterization for `compositionalRateClass`. -/
@[simp, grind =]
theorem mem_compositionalRateClass {ρ : ℝ → ℝ} {hρ : Continuous ρ} {γ : ℝ}
    {f : Lp ℝ 2 unitIntervalMeasure} :
    f ∈ compositionalRateClass ρ hρ γ ↔
      ∃ C : Set (Lp ℝ 2 unitIntervalMeasure), (γ : EReal) ≤ nnApproxRate1D ρ hρ C ∧ f ∈ C := by
  simp [compositionalRateClass_def]

/-- For every `γ : ℝ`, the Riesz approximation rate of `compositionalRateClass Real.relu _ γ`
is at most `1 / 2` (`arxiv_version.tex`, Section 4). -/
theorem rieszApproxRate_compositionalRateClass_le (γ : ℝ) :
    rieszApproxRate (compositionalRateClass Real.relu Real.continuous_relu γ) ≤
      ((1 / 2 : ℝ) : EReal) := by
  have hbound : ∀ r : ℝ, 1 / 2 < r →
      rieszApproxRate (compositionalRateClass Real.relu Real.continuous_relu γ) ≤ (r : EReal) := by
    intro r hr
    let α : ℝ := 1 / 4
    let β : ℝ := 1 / 8
    have hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hβ : β ∈ Set.Ioo (0 : ℝ) α := ⟨by norm_num, by norm_num⟩
    let μ : ℝ := max 1 γ * α
    have hμ : 0 < μ := by dsimp [μ, α]; positivity
    have hγ_le_mu_div : γ ≤ μ / α := by
      have h1 : γ * α ≤ max 1 γ * α := mul_le_mul_of_nonneg_right (le_max_right 1 γ) hα.1.le
      exact (le_div_iff₀ hα.1).mpr h1
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + μ / ((k : ℝ) * (α - β)))
        Filter.atTop (nhds (1 / 2)) := by
      have hab : 0 < α - β := sub_pos.mpr hβ.2
      have hinv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hterm : Filter.Tendsto (fun k : ℕ ↦ (μ / (α - β)) * (k : ℝ)⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using hinv.const_mul (μ / (α - β))
      have hsum : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + (μ / (α - β)) * (k : ℝ)⁻¹)
          Filter.atTop (nhds (1 / 2)) := by
        simpa using tendsto_const_nhds.add hterm
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
      congr 1
      field_simp [hk_ne, hab.ne']
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop 1).and (hlim.eventually (Iic_mem_nhds hr)))
    obtain ⟨hk1, hkr⟩ := hk₀ k₀ le_rfl
    have hsub : spoonUnion (toySpoonFamily k₀ hk1 hα hβ hμ) ⊆
        compositionalRateClass Real.relu Real.continuous_relu γ := by
      intro f hf
      rw [mem_compositionalRateClass]
      refine ⟨spoonUnion (toySpoonFamily k₀ hk1 hα hβ hμ), ?_, hf⟩
      exact (EReal.coe_le_coe_iff.mpr hγ_le_mu_div).trans
        (nnApproxRate1D_toySpoonFamily_ge k₀ hk1 hα hβ hμ)
    calc
      rieszApproxRate (compositionalRateClass Real.relu Real.continuous_relu γ)
          ≤ rieszApproxRate (spoonUnion (toySpoonFamily k₀ hk1 hα hβ hμ)) :=
            rieszApproxRate_anti_set hsub
      _ ≤ ((1 / 2 + μ / ((k₀ : ℝ) * (α - β)) : ℝ) : EReal) :=
            rieszApproxRate_toySpoonFamily_le k₀ hk1 hα hβ hμ
      _ ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hkr
  by_contra! hgt
  set L : EReal := rieszApproxRate (compositionalRateClass Real.relu Real.continuous_relu γ)
  cases hL : L using EReal.rec with
  | bot => rw [hL] at hgt; exact not_lt_bot hgt
  | top =>
    have h1 := hbound 1 (by norm_num)
    rw [hL] at h1
    exact not_lt_of_ge h1 (EReal.coe_lt_top 1)
  | coe s =>
    rw [hL] at hgt
    have hs : 1 / 2 < s := EReal.coe_lt_coe_iff.mp hgt
    have h1 := hbound ((1 / 2 + s) / 2) (by linarith)
    rw [hL] at h1
    have h2 : s ≤ (1 / 2 + s) / 2 := EReal.coe_le_coe_iff.mp h1
    linarith

end

end

end Papers.arxiv_2606_08727

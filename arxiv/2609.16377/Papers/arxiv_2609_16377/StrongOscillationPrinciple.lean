module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faustin Adiceam, Volodymyr Pavlenkov,
   Evgeniy Zorin, "Rational Points near Monofractal Curves and the Strong Oscillation
   Principle", arXiv:2609.16377, https://arxiv.org/abs/2609.16377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.CurveRationalPoints

/-!
# Proof of the Strong Oscillation Principle

This module formalizes the Strong Oscillation Principle of Faustin Adiceam, Volodymyr Pavlenkov,
and Evgeniy Zorin (`arXiv:2609.16377`) under standard Lean axioms. Given a strongly uniformly
oscillating function `f : ℝ → ℝ` with exponent `γ ∈ (0, 1)` on a compact order-connected interval
`I ⊆ ℝ` with nonempty interior, a Diophantine exponent `α ∈ (0, (1 - γ) / γ)`, and a proximity
schedule `δ : ℕ → ℝ` taking values in `(0, 1 / 4]` and satisfying `Q ^ (-α) = O(δ Q)` as `Q → ∞`,
we establish matching upper and lower asymptotic bounds showing that the multiplicity-counted
rational point count `rationalPointCount f I (δ Q) Q` near the graph of `f` has exact order
`Θ((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞`. As a consequence, every strongly uniformly oscillating
curve on `I` satisfies the Oscillation Principle `OscillationPrincipleFor f I γ`.

## Main declarations

* `Papers.arxiv_2609_16377.rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn`:
  quantitative eventual two-sided positive-constant bounds on `rationalPointCount f I (δ Q) Q`
  against `(δ Q / Q) ^ γ * Q ^ 3`.
* `Papers.arxiv_2609_16377.rationalPointCount_isBigO_of_isStronglyUniformlyOscillatingOn`:
  upper asymptotic bound `rationalPointCount f I (δ Q) Q = O((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞`.
* `Papers.arxiv_2609_16377.isBigO_rationalPointCount_of_isStronglyUniformlyOscillatingOn`:
  lower asymptotic bound `(δ Q / Q) ^ γ * Q ^ 3 = O(rationalPointCount f I (δ Q) Q)` as `Q → ∞`.
* `Papers.arxiv_2609_16377.rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn`,
  `Papers.arxiv_2609_16377.rationalPointCount_Icc_isTheta_of_isStronglyUniformlyOscillatingOn`:
  the Strong Oscillation Principle `rationalPointCount f I (δ Q) Q = Θ((δ Q / Q) ^ γ * Q ^ 3)` on
  compact order-connected intervals with nonempty interior and on nondegenerate closed intervals
  `[a, b]`.
* `Papers.arxiv_2609_16377.rationalPointCount_asymp_of_forall_rpow_le`: companion formulation
  under an explicit uniform positive-constant lower bound `c * Q ^ (-α) ≤ δ Q` for `Q ≥ 1` and
  global range `δ Q ∈ (0, 1 / 4]`.
* `Papers.arxiv_2609_16377.oscillationPrincipleFor_of_isStronglyUniformlyOscillatingOn`,
  `Papers.arxiv_2609_16377.oscillationPrincipleFor_Icc_of_isStronglyUniformlyOscillatingOn`:
  unconditional verification of `OscillationPrincipleFor f I γ` for strongly uniformly oscillating
  curves.

## Source correspondence

Corresponds to `oscprincip__2_.tex` (`arXiv:2609.16377`):
* `\label{mainthm}` and `\label{sec3}`:
  `rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn`,
  `rationalPointCount_isBigO_of_isStronglyUniformlyOscillatingOn`,
  `isBigO_rationalPointCount_of_isStronglyUniformlyOscillatingOn`,
  `rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn`,
  `rationalPointCount_Icc_isTheta_of_isStronglyUniformlyOscillatingOn`,
  `rationalPointCount_asymp_of_forall_rpow_le`.
* `\label{conjoscprin}` (verified unconditionally under strong uniform oscillation):
  `oscillationPrincipleFor_of_isStronglyUniformlyOscillatingOn`,
  `oscillationPrincipleFor_Icc_of_isStronglyUniformlyOscillatingOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16377

open Asymptotics Monofractal
open scoped Topology

/-! ### 1. Asymptotic divergence and vertical-section lattice helpers -/

private lemma tendsto_mul_div_rpow_atTop {γ α : ℝ} (hγ : 0 < γ) (hα : α < (1 - γ) / γ)
    {δ : ℕ → ℝ} (hδ_pos : ∀ Q ≥ 1, 0 < δ Q)
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ) * (δ Q / (Q : ℝ)) ^ γ) Filter.atTop Filter.atTop := by
  have hαγ : α * γ < 1 - γ := (lt_div_iff₀ hγ).mp hα
  let θ : ℝ := 1 - γ - α * γ
  have hθ : 0 < θ := by dsimp [θ]; linarith
  obtain ⟨K, hK_pos, hK_ev⟩ := Asymptotics.isBigO_iff'.mp hδ_lo
  obtain ⟨Q₁, hQ₁⟩ := Filter.eventually_atTop.mp hK_ev
  let c₀ : ℝ := K⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr hK_pos
  have hev : ∀ᶠ Q : ℕ in Filter.atTop,
      c₀ ^ γ * (Q : ℝ) ^ θ ≤ (Q : ℝ) * (δ Q / (Q : ℝ)) ^ γ := by
    filter_upwards [Filter.eventually_ge_atTop (max Q₁ 1)] with Q hQ
    have hQQ₁ : Q₁ ≤ Q := (le_max_left Q₁ 1).trans hQ
    have hQ1 : 1 ≤ Q := (le_max_right Q₁ 1).trans hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
    have hδQ_pos : 0 < δ Q := hδ_pos Q hQ1
    have hrpow_nonneg : 0 ≤ (Q : ℝ) ^ (-α) := Real.rpow_nonneg hQ_pos.le (-α)
    have hnorm := hQ₁ Q hQQ₁
    rw [Real.norm_of_nonneg hrpow_nonneg, Real.norm_of_nonneg hδQ_pos.le] at hnorm
    have hlo_δ : c₀ * (Q : ℝ) ^ (-α) ≤ δ Q := (inv_mul_le_iff₀ hK_pos).mpr hnorm
    have hrpow_lo : c₀ ^ γ * (Q : ℝ) ^ (-α * γ) ≤ δ Q ^ γ := by
      calc
        c₀ ^ γ * (Q : ℝ) ^ (-α * γ)
          = c₀ ^ γ * ((Q : ℝ) ^ (-α)) ^ γ := by rw [Real.rpow_mul hQ_pos.le]
        _ = (c₀ * (Q : ℝ) ^ (-α)) ^ γ := (Real.mul_rpow hc₀.le hrpow_nonneg).symm
        _ ≤ δ Q ^ γ := Real.rpow_le_rpow (mul_nonneg hc₀.le hrpow_nonneg) hlo_δ hγ.le
    have hsplit_Q :
        (Q : ℝ) * (δ Q / (Q : ℝ)) ^ γ = δ Q ^ γ * (Q : ℝ) ^ (1 - γ) := by
      rw [Real.div_rpow hδQ_pos.le hQ_pos.le, Real.rpow_sub hQ_pos 1 γ, Real.rpow_one]
      ring
    have hexp_eq : -α * γ + (1 - γ) = θ := by dsimp [θ]; ring
    calc
      c₀ ^ γ * (Q : ℝ) ^ θ
        = c₀ ^ γ * ((Q : ℝ) ^ (-α * γ) * (Q : ℝ) ^ (1 - γ)) := by
            rw [← Real.rpow_add hQ_pos, hexp_eq]
      _ = (c₀ ^ γ * (Q : ℝ) ^ (-α * γ)) * (Q : ℝ) ^ (1 - γ) := (mul_assoc _ _ _).symm
      _ ≤ δ Q ^ γ * (Q : ℝ) ^ (1 - γ) :=
            mul_le_mul_of_nonneg_right hrpow_lo (Real.rpow_nonneg hQ_pos.le (1 - γ))
      _ = (Q : ℝ) * (δ Q / (Q : ℝ)) ^ γ := hsplit_Q.symm
  have htend_base : Filter.Tendsto (fun Q : ℕ ↦ c₀ ^ γ * (Q : ℝ) ^ θ)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hc₀ γ)
      ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)
  exact Filter.tendsto_atTop_mono' Filter.atTop hev htend_base

private lemma exists_Icc_eq_verticalSection_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {s η : ℝ} (hη : 0 ≤ η)
    (hs : s ∈ Set.Icc (a - η) (b + η)) :
    ∃ u v : ℝ, u ≤ v ∧
      verticalSection f (Set.Icc a b) s η = Set.Icc u v ∧
      v - u = oscOn f (horizontalWindow (Set.Icc a b) s η) + 2 * η := by
  have hne : (horizontalWindow (Set.Icc a b) s η).Nonempty :=
    (horizontalWindow_Icc_nonempty_iff hab hη).mpr hs
  let u : ℝ := sInf (f '' horizontalWindow (Set.Icc a b) s η) - η
  let v : ℝ := sSup (f '' horizontalWindow (Set.Icc a b) s η) + η
  have hvs : verticalSection f (Set.Icc a b) s η = Set.Icc u v :=
    verticalSection_eq_Icc isCompact_Icc Set.ordConnected_Icc hf hη hne
  obtain ⟨x₀, hx₀⟩ := hne
  have hmem : f x₀ ∈ verticalSection f (Set.Icc a b) s η := by
    rw [mem_verticalSection_iff, mem_tubularNeighborhood_iff_exists_horizontalWindow
      isCompact_Icc hf]
    exact ⟨x₀, hx₀, by simp [hη]⟩
  have huv : u ≤ v := Set.nonempty_Icc.mp ⟨f x₀, hvs ▸ hmem⟩
  have hlen : v - u = oscOn f (horizontalWindow (Set.Icc a b) s η) + 2 * η := by
    rw [← Real.volume_real_Icc_of_le huv, ← hvs,
      volume_real_verticalSection_eq isCompact_Icc Set.ordConnected_Icc hf hη ⟨x₀, hx₀⟩]
  exact ⟨u, v, huv, hvs, hlen⟩

private lemma card_Icc_ceil_floor_bounds {q : ℤ} (hq : 1 ≤ q) {u v : ℝ} (huv : u ≤ v) :
    (q : ℝ) * (v - u) - 1 ≤ ((Finset.Icc ⌈(q : ℝ) * u⌉ ⌊(q : ℝ) * v⌋).card : ℝ) ∧
      ((Finset.Icc ⌈(q : ℝ) * u⌉ ⌊(q : ℝ) * v⌋).card : ℝ) ≤ (q : ℝ) * (v - u) + 1 := by
  let L : ℤ := ⌈(q : ℝ) * u⌉
  let U : ℤ := ⌊(q : ℝ) * v⌋
  have hL_ge : (q : ℝ) * u ≤ (L : ℝ) := Int.le_ceil _
  have hL_lt : (L : ℝ) < (q : ℝ) * u + 1 := Int.ceil_lt_add_one _
  have hU_le : (U : ℝ) ≤ (q : ℝ) * v := Int.floor_le _
  have hU_gt : (q : ℝ) * v - 1 < (U : ℝ) := Int.sub_one_lt_floor _
  by_cases hLU : L ≤ U
  · have hcard : ((Finset.Icc L U).card : ℤ) = U + 1 - L := Int.card_Icc_of_le L U (by omega)
    have hcast : ((Finset.Icc L U).card : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
      exact_mod_cast (by omega : ((Finset.Icc L U).card : ℤ) = U - L + 1)
    rw [hcast]
    exact ⟨by linarith, by linarith⟩
  · have hUL : (U : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : U + 1 ≤ L)
    rw [Finset.Icc_eq_empty hLU, Finset.card_empty, Nat.cast_zero]
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 0 ≤ q)
    have hprod_nonneg : 0 ≤ (q : ℝ) * (v - u) := mul_nonneg hq_nonneg (sub_nonneg.mpr huv)
    exact ⟨by linarith, by linarith⟩

/-! ### 2. Quantitative upper and lower bounds on closed intervals -/

private lemma rationalPointCount_Icc_eventually_le {f : ℝ → ℝ} {a b γ α : ℝ} (hab : a < b)
    (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) γ) (hα : α < (1 - γ) / γ)
    {δ : ℕ → ℝ} (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ Q₂ ≥ 1, ∀ Q ≥ Q₂,
      (rationalPointCount f (Set.Icc a b) (δ Q) Q : ℝ) ≤
        c₂ * ((δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) := by
  let I : Set ℝ := Set.Icc a b
  have hint : (interior I).Nonempty := by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab
  obtain ⟨hγ, _, C_f, η_f, _, hC_f, hη_f, hosc⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc isCompact_Icc Set.ordConnected_Icc hint).mp hf
  have hf_cont : ContinuousOn f I := hf.continuousOn isCompact_Icc Set.ordConnected_Icc hint
  have htend := tendsto_mul_div_rpow_atTop hγ.1 hα (fun Q hQ ↦ (hδ Q hQ).1) hδ_lo
  obtain ⟨Q_div, hQ_div⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop 1)
  let A_f : ℝ := C_f * (2 : ℝ) ^ γ + 2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hA_f : 0 < A_f := by positivity
  let c₂ : ℝ := (b - a + 2) * (A_f + 1)
  let Q₂ : ℕ := max (max Q_div 1) (⌈1 / η_f⌉₊ + 1)
  refine ⟨c₂, by positivity, Q₂, le_trans (le_max_right Q_div 1) (le_max_left _ _), fun Q hQ ↦ ?_⟩
  have hQ_ge_div : Q_div ≤ Q := ((le_max_left Q_div 1).trans (le_max_left _ _)).trans hQ
  have hQ1 : 1 ≤ Q := ((le_max_right Q_div 1).trans (le_max_left _ _)).trans hQ
  have hQ_ηf : ⌈1 / η_f⌉₊ + 1 ≤ Q := (le_max_right _ _).trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hQ_ge_one : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
  obtain ⟨hδ_pos, hδ_le⟩ := hδ Q hQ1
  let η : ℝ := δ Q / (Q : ℝ)
  have hη_pos : 0 < η := div_pos hδ_pos hQ_pos
  have hη_le_quarter : η ≤ 1 / 4 := by
    dsimp [η]
    exact (div_le_iff₀ hQ_pos).mpr (by linarith)
  have htwo_η_le_ηf : 2 * η ≤ η_f := by
    have hceil : 1 / η_f ≤ (Q : ℝ) :=
      (Nat.le_ceil (1 / η_f)).trans (by exact_mod_cast Nat.le_of_succ_le hQ_ηf)
    have hone_le : 1 ≤ (Q : ℝ) * η_f := (div_le_iff₀ hη_f).mp hceil
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ hQ_pos]
    linarith
  have hone_le_Qη : 1 ≤ (Q : ℝ) * η ^ γ := hQ_div Q hQ_ge_div
  have hη_le_rpow : η ≤ η ^ γ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hη_pos (by linarith) hγ.2.le
  rw [rationalPointCount_Icc_eq_sum hab.le hf_cont hδ_pos.le hQ1, Nat.cast_sum]
  let R_hi : ℝ := (A_f + 1) * ((Q : ℝ) * η ^ γ)
  have hR_hi_nonneg : 0 ≤ R_hi := by positivity
  have hinner_le : ∀ q ∈ Finset.Icc (1 : ℤ) (Q : ℤ),
      (∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
        (Nat.card { r : ℤ |
          (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ)) ≤
        ((b - a + 2) * (Q : ℝ)) * R_hi := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hterm_le : ∀ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
        (Nat.card { r : ℤ |
          (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) ≤ R_hi := by
      intro p hp
      obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hp
      have hp_lo' : (q : ℝ) * (a - η) ≤ (p : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast hp_lo)
      have hp_hi' : (p : ℝ) ≤ (q : ℝ) * (b + η) :=
        (by exact_mod_cast hp_hi : (p : ℝ) ≤ (⌊(q : ℝ) * (b + η)⌋ : ℝ)).trans (Int.floor_le _)
      let s : ℝ := (p : ℝ) / (q : ℝ)
      have hs : s ∈ Set.Icc (a - η) (b + η) :=
        ⟨(le_div_iff₀ hq_pos).mpr (by linarith), (div_le_iff₀ hq_pos).mpr (by linarith)⟩
      obtain ⟨u_V, v_V, huv_V, hvs_eq, hv_sub_u⟩ :=
        exists_Icc_eq_verticalSection_Icc hab.le hf_cont hη_pos.le hs
      have hosc_le : oscOn f (horizontalWindow I s η) ≤ C_f * (2 : ℝ) ^ γ * η ^ γ := by
        have hwin_eq : horizontalWindow I s η = Set.Icc (max a (s - η)) (min b (s + η)) := by
          rw [horizontalWindow_def, Set.Icc_inter_Icc]
        have hne_win := (horizontalWindow_Icc_nonempty_iff hab.le hη_pos.le).mpr hs
        rw [hwin_eq]
        rcases eq_or_lt_of_le (Set.nonempty_Icc.mp (hwin_eq ▸ hne_win)) with heq | hlt
        · rw [heq, Set.Icc_self, oscOn_singleton]
          positivity
        · have hsub : Set.Icc (max a (s - η)) (min b (s + η)) ⊆ I :=
            Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
          have hlen_le : min b (s + η) - max a (s - η) ≤ 2 * η := by
            linarith [le_max_right a (s - η), min_le_right b (s + η)]
          have hhi := (hosc _ _ hlt hsub (hlen_le.trans htwo_η_le_ηf)).2.2
          calc
            oscOn f (Set.Icc (max a (s - η)) (min b (s + η)))
              ≤ C_f * (min b (s + η) - max a (s - η)) ^ γ := hhi
            _ ≤ C_f * (2 * η) ^ γ := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (sub_pos.mpr hlt).le hlen_le hγ.1.le) hC_f.le
            _ = C_f * (2 : ℝ) ^ γ * η ^ γ := by
                rw [Real.mul_rpow zero_le_two hη_pos.le]
                ring
      have hv_len_le : v_V - u_V ≤ A_f * η ^ γ := by
        dsimp [A_f]
        linarith
      rw [hvs_eq]
      calc
        (Nat.card { r : ℤ | (r : ℝ) / (q : ℝ) ∈ Set.Icc u_V v_V } : ℝ)
          ≤ (q : ℝ) * (v_V - u_V) + 1 := (card_int_div_mem_Icc_bounds hq1 huv_V).2
        _ ≤ (Q : ℝ) * (A_f * η ^ γ) + 1 := by
            have h1 : (q : ℝ) * (v_V - u_V) ≤ (Q : ℝ) * (A_f * η ^ γ) :=
              mul_le_mul hq_le_Q hv_len_le (sub_nonneg.mpr huv_V) hQ_pos.le
            linarith
        _ ≤ R_hi := by dsimp [R_hi]; linarith
    have hp_card : ((Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋).card : ℝ) ≤
        (b - a + 2) * (Q : ℝ) := by
      have hcard_hi := (card_Icc_ceil_floor_bounds hq1 (by linarith : a - η ≤ b + η)).2
      have hstep : b + η - (a - η) ≤ b - a + 1 := by linarith
      calc
        ((Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋).card : ℝ)
          ≤ (q : ℝ) * (b + η - (a - η)) + 1 := hcard_hi
        _ ≤ (Q : ℝ) * (b - a + 1) + (Q : ℝ) := by
            have hmul : (q : ℝ) * (b + η - (a - η)) ≤ (Q : ℝ) * (b - a + 1) :=
              mul_le_mul hq_le_Q hstep (by linarith) hQ_pos.le
            linarith
        _ = (b - a + 2) * (Q : ℝ) := by ring
    calc
      (∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
          (Nat.card { r : ℤ |
            (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ))
        ≤ ∑ _p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋, R_hi :=
            Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋).card : ℝ) * R_hi := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b - a + 2) * (Q : ℝ)) * R_hi := mul_le_mul_of_nonneg_right hp_card hR_hi_nonneg
  have hQ_card : ((Finset.Icc (1 : ℤ) (Q : ℤ)).card : ℝ) = (Q : ℝ) := by
    have hcard_z : ((Finset.Icc (1 : ℤ) (Q : ℤ)).card : ℤ) = (Q : ℤ) + 1 - 1 :=
      Int.card_Icc_of_le 1 (Q : ℤ) (by omega)
    exact_mod_cast (by omega : ((Finset.Icc (1 : ℤ) (Q : ℤ)).card : ℤ) = (Q : ℤ))
  calc
    (∑ q ∈ Finset.Icc (1 : ℤ) (Q : ℤ),
        (∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
          Nat.card { r : ℤ |
            (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℕ) : ℝ)
      = ∑ q ∈ Finset.Icc (1 : ℤ) (Q : ℤ),
          ∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
            (Nat.card { r : ℤ |
              (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) := by
          simp_rw [Nat.cast_sum]
    _ ≤ ∑ _q ∈ Finset.Icc (1 : ℤ) (Q : ℤ), ((b - a + 2) * (Q : ℝ)) * R_hi :=
          Finset.sum_le_sum hinner_le
    _ = (Q : ℝ) * (((b - a + 2) * (Q : ℝ)) * R_hi) := by
          rw [Finset.sum_const, nsmul_eq_mul, hQ_card]
    _ = c₂ * (η ^ γ * (Q : ℝ) ^ 3) := by dsimp [c₂, R_hi]; ring

private lemma rationalPointCount_Icc_eventually_ge {f : ℝ → ℝ} {a b γ α : ℝ} (hab : a < b)
    (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) γ) (hα : α < (1 - γ) / γ)
    {δ : ℕ → ℝ} (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ Q₁ ≥ 1, ∀ Q ≥ Q₁,
      c₁ * ((δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) ≤
        (rationalPointCount f (Set.Icc a b) (δ Q) Q : ℝ) := by
  let I : Set ℝ := Set.Icc a b
  have hint : (interior I).Nonempty := by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab
  obtain ⟨hγ, c_f, _, η_f, hc_f, _, hη_f, hosc⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc isCompact_Icc Set.ordConnected_Icc hint).mp hf
  have hf_cont : ContinuousOn f I := hf.continuousOn isCompact_Icc Set.ordConnected_Icc hint
  have hbddI : Bornology.IsBounded (f '' I) :=
    hf.isBounded_image isCompact_Icc Set.ordConnected_Icc hint
  have htend := tendsto_mul_div_rpow_atTop hγ.1 hα (fun Q hQ ↦ (hδ Q hQ).1) hδ_lo
  obtain ⟨Q_div, hQ_div⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (4 / c_f))
  let L_I : ℝ := b - a
  have hL_pos : 0 < L_I := sub_pos.mpr hab
  let a_star : ℝ := a + L_I / 4
  let b_star : ℝ := b - L_I / 4
  let c₁ : ℝ := L_I * c_f / 64
  let Q_geom : ℕ := max 2 (max (⌈1 / η_f⌉₊ + 1) (⌈8 / L_I⌉₊ + 1))
  let Q₁ : ℕ := max Q_div Q_geom
  refine ⟨c₁, by positivity, Q₁,
    le_trans (by omega : 1 ≤ 2) ((le_max_left 2 _).trans (le_max_right _ _)), fun Q hQ ↦ ?_⟩
  have hQ_ge_div : Q_div ≤ Q := (le_max_left _ _).trans hQ
  have hQ_ge_geom : Q_geom ≤ Q := (le_max_right _ _).trans hQ
  have hQ2 : 2 ≤ Q := (le_max_left 2 _).trans hQ_ge_geom
  have hQ1 : 1 ≤ Q := by omega
  have hQ_ηf : ⌈1 / η_f⌉₊ + 1 ≤ Q :=
    ((le_max_left _ _).trans (le_max_right 2 _)).trans hQ_ge_geom
  have hQ_L : ⌈8 / L_I⌉₊ + 1 ≤ Q :=
    ((le_max_right _ _).trans (le_max_right 2 _)).trans hQ_ge_geom
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  obtain ⟨hδ_pos, hδ_le⟩ := hδ Q hQ1
  let η : ℝ := δ Q / (Q : ℝ)
  have hη_pos : 0 < η := div_pos hδ_pos hQ_pos
  have hη_le_ηf : η ≤ η_f := by
    have hceil : 1 / η_f ≤ (Q : ℝ) :=
      (Nat.le_ceil (1 / η_f)).trans (by exact_mod_cast Nat.le_of_succ_le hQ_ηf)
    have hone_le : 1 ≤ (Q : ℝ) * η_f := (div_le_iff₀ hη_f).mp hceil
    dsimp [η]
    exact (div_le_iff₀ hQ_pos).mpr (by linarith)
  have hQL_ge : 8 ≤ L_I * (Q : ℝ) := by
    have hceil : 8 / L_I ≤ (Q : ℝ) :=
      (Nat.le_ceil (8 / L_I)).trans (by exact_mod_cast Nat.le_of_succ_le hQ_L)
    have hmul := (div_le_iff₀ hL_pos).mp hceil
    linarith [mul_comm (Q : ℝ) L_I]
  have hη_le_quarter_L : η ≤ L_I / 4 := by
    dsimp [η]
    rw [div_le_iff₀ hQ_pos]
    linarith
  have hQη_ge : 4 / c_f ≤ (Q : ℝ) * η ^ γ := hQ_div Q hQ_ge_div
  let m : ℕ := (Q + 1) / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmQ : m ≤ Q := by dsimp [m]; omega
  have hQ_sub : Finset.Icc (m : ℤ) (Q : ℤ) ⊆ Finset.Icc (1 : ℤ) (Q : ℤ) :=
    Finset.Icc_subset_Icc (by exact_mod_cast hm1) le_rfl
  let R_lo : ℝ := (c_f / 4) * ((Q : ℝ) * η ^ γ)
  have hR_lo_nonneg : 0 ≤ R_lo := by positivity
  have hinner_ge : ∀ q ∈ Finset.Icc (m : ℤ) (Q : ℤ),
      ((L_I / 8) * (Q : ℝ)) * R_lo ≤
        ∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
          (Nat.card { r : ℤ |
            (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) := by
    intro q hq
    obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Icc.mp hq
    have hq1 : 1 ≤ q := le_trans (by exact_mod_cast hm1) hq_lo
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_ge_half : (Q : ℝ) / 2 ≤ (q : ℝ) := by
      have hm_nat : Q ≤ 2 * m := by dsimp [m]; omega
      have hm_real : (Q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_nat
      have hmq_real : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
      linarith
    let P_star : Finset ℤ := Finset.Icc ⌈(q : ℝ) * a_star⌉ ⌊(q : ℝ) * b_star⌋
    have hP_sub : P_star ⊆ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋ := by
      refine Finset.Icc_subset_Icc (Int.ceil_mono ?_) (Int.floor_mono ?_)
      · exact mul_le_mul_of_nonneg_left (by dsimp [a_star]; linarith) hq_pos.le
      · exact mul_le_mul_of_nonneg_left (by dsimp [b_star]; linarith) hq_pos.le
    have hterm_ge : ∀ p ∈ P_star,
        R_lo ≤ (Nat.card { r : ℤ |
          (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) := by
      intro p hp
      obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hp
      have hp_lo' : (q : ℝ) * a_star ≤ (p : ℝ) :=
        (Int.le_ceil _).trans (by exact_mod_cast hp_lo)
      have hp_hi' : (p : ℝ) ≤ (q : ℝ) * b_star :=
        (by exact_mod_cast hp_hi : (p : ℝ) ≤ (⌊(q : ℝ) * b_star⌋ : ℝ)).trans (Int.floor_le _)
      let s : ℝ := (p : ℝ) / (q : ℝ)
      have hs_star : s ∈ Set.Icc a_star b_star :=
        ⟨(le_div_iff₀ hq_pos).mpr (by linarith), (div_le_iff₀ hq_pos).mpr (by linarith)⟩
      have hs_outer : s ∈ Set.Icc (a - η) (b + η) :=
        ⟨by dsimp [a_star] at hs_star; linarith [hs_star.1],
          by dsimp [b_star] at hs_star; linarith [hs_star.2]⟩
      obtain ⟨u_V, v_V, huv_V, hvs_eq, hv_sub_u⟩ :=
        exists_Icc_eq_verticalSection_Icc hab.le hf_cont hη_pos.le hs_outer
      have hJ_sub_I : Set.Icc s (s + η) ⊆ I :=
        Set.Icc_subset_Icc (by dsimp [a_star] at hs_star; linarith [hs_star.1])
          (by dsimp [b_star] at hs_star; linarith [hs_star.2])
      have hJ_sub_win : Set.Icc s (s + η) ⊆ horizontalWindow I s η := by
        intro x hx
        rw [mem_horizontalWindow_iff]
        exact ⟨hJ_sub_I hx, by linarith [hx.1], hx.2⟩
      have hosc_ge : c_f * η ^ γ ≤ oscOn f (horizontalWindow I s η) := by
        have hlo := (hosc s (s + η) (by linarith) hJ_sub_I (by linarith)).2.1
        have hlen : s + η - s = η := by ring
        rw [hlen] at hlo
        exact hlo.trans
          (oscOn_mono hJ_sub_win (hbddI.subset (Set.image_mono Set.inter_subset_left)))
      have hv_len_ge : c_f * η ^ γ ≤ v_V - u_V := by linarith
      have hprod_ge_two : 2 ≤ (q : ℝ) * (c_f * η ^ γ) := by
        have h1 : (c_f / 2) * (4 / c_f) ≤ (c_f / 2) * ((Q : ℝ) * η ^ γ) :=
          mul_le_mul_of_nonneg_left hQη_ge (by positivity)
        have h2 : (c_f / 2) * (4 / c_f) = 2 := by field_simp [hc_f.ne']; ring
        have h3 : (c_f / 2) * ((Q : ℝ) * η ^ γ) ≤ (q : ℝ) * (c_f * η ^ γ) := by
          have hmul := mul_le_mul_of_nonneg_right hq_ge_half
            (by positivity : 0 ≤ c_f * η ^ γ)
          linarith
        linarith
      rw [hvs_eq]
      have hcard_lo := (card_int_div_mem_Icc_bounds hq1 huv_V).1
      have hmul_v : (q : ℝ) * (c_f * η ^ γ) ≤ (q : ℝ) * (v_V - u_V) :=
        mul_le_mul_of_nonneg_left hv_len_ge hq_pos.le
      have hR_le_half : R_lo ≤ (q : ℝ) * (c_f * η ^ γ) / 2 := by
        dsimp [R_lo]
        have hmul := mul_le_mul_of_nonneg_right hq_ge_half
          (by positivity : 0 ≤ (c_f / 2) * η ^ γ)
        linarith
      linarith
    have hp_card : (L_I / 8) * (Q : ℝ) ≤ (P_star.card : ℝ) := by
      have hab_star : a_star ≤ b_star := by dsimp [a_star, b_star]; linarith
      have hcard_lo := (card_Icc_ceil_floor_bounds hq1 hab_star).1
      have hlen_star : b_star - a_star = L_I / 2 := by dsimp [a_star, b_star]; ring
      rw [hlen_star] at hcard_lo
      have hqL_ge_two : 2 ≤ (q : ℝ) * (L_I / 2) := by
        have hmul := mul_le_mul_of_nonneg_right hq_ge_half (by positivity : 0 ≤ L_I / 2)
        linarith
      have hhalf_ge : (L_I / 8) * (Q : ℝ) ≤ (q : ℝ) * (L_I / 2) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hq_ge_half (by positivity : 0 ≤ L_I / 4)
        linarith
      linarith
    calc
      ((L_I / 8) * (Q : ℝ)) * R_lo
        ≤ (P_star.card : ℝ) * R_lo := mul_le_mul_of_nonneg_right hp_card hR_lo_nonneg
      _ = ∑ _p ∈ P_star, R_lo := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_star,
            (Nat.card { r : ℤ |
              (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
            (Nat.card { r : ℤ |
              (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ Nat.cast_nonneg _
  have hQ_dyad_card : (Q : ℝ) / 2 ≤ ((Finset.Icc (m : ℤ) (Q : ℤ)).card : ℝ) := by
    have hcard_z : ((Finset.Icc (m : ℤ) (Q : ℤ)).card : ℤ) = (Q : ℤ) + 1 - (m : ℤ) :=
      Int.card_Icc_of_le (m : ℤ) (Q : ℤ) (by omega)
    have htwo_card_z : (Q : ℤ) ≤ 2 * ((Finset.Icc (m : ℤ) (Q : ℤ)).card : ℤ) := by
      dsimp [m] at hcard_z ⊢
      omega
    have htwo_card_r : (Q : ℝ) ≤ 2 * ((Finset.Icc (m : ℤ) (Q : ℤ)).card : ℝ) := by
      exact_mod_cast htwo_card_z
    linarith
  rw [rationalPointCount_Icc_eq_sum hab.le hf_cont hδ_pos.le hQ1, Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  calc
    c₁ * (η ^ γ * (Q : ℝ) ^ 3)
      = ((Q : ℝ) / 2) * (((L_I / 8) * (Q : ℝ)) * R_lo) := by dsimp [c₁, R_lo]; ring
    _ ≤ ((Finset.Icc (m : ℤ) (Q : ℤ)).card : ℝ) * (((L_I / 8) * (Q : ℝ)) * R_lo) :=
          mul_le_mul_of_nonneg_right hQ_dyad_card (by positivity)
    _ = ∑ _q ∈ Finset.Icc (m : ℤ) (Q : ℤ), ((L_I / 8) * (Q : ℝ)) * R_lo := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Finset.Icc (m : ℤ) (Q : ℤ),
          ∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
            (Nat.card { r : ℤ |
              (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) :=
          Finset.sum_le_sum hinner_ge
    _ ≤ ∑ q ∈ Finset.Icc (1 : ℤ) (Q : ℤ),
          ∑ p ∈ Finset.Icc ⌈(q : ℝ) * (a - η)⌉ ⌊(q : ℝ) * (b + η)⌋,
            (Nat.card { r : ℤ |
              (r : ℝ) / (q : ℝ) ∈ verticalSection f I ((p : ℝ) / (q : ℝ)) η } : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-! ### 3. Main Strong Oscillation Principle theorems -/

/-- Quantitative eventual form of the Strong Oscillation Principle: for any strongly uniformly
oscillating function `f : ℝ → ℝ` with exponent `γ` on a compact order-connected interval `I ⊆ ℝ`
with nonempty interior, any exponent `α ∈ (0, (1 - γ) / γ)`, and any proximity schedule
`δ : ℕ → ℝ` satisfying `δ Q ∈ (0, 1 / 4]` for `Q ≥ 1` and `Q ^ (-α) = O(δ Q)` as `Q → ∞`, there
exist positive constants `c₁, c₂ > 0` and a threshold `Q₀ ≥ 1` such that
`c₁ * ((δ Q / Q) ^ γ * Q ^ 3) ≤ rationalPointCount f I (δ Q) Q ≤ c₂ * ((δ Q / Q) ^ γ * Q ^ 3)`
for all `Q ≥ Q₀`. -/
theorem rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I γ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - γ) / γ)) {δ : ℕ → ℝ}
    (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ Q₀ ≥ 1, ∀ Q ≥ Q₀,
      c₁ * ((δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) ≤
        (rationalPointCount f I (δ Q) Q : ℝ) ∧
      (rationalPointCount f I (δ Q) Q : ℝ) ≤
        c₂ * ((δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) := by
  obtain ⟨a, b, hab, rfl⟩ := eq_Icc_of_isCompact_ordConnected_interior_nonempty hK hO hI
  obtain ⟨c₁, hc₁, Q₁, hQ₁, hlo⟩ :=
    rationalPointCount_Icc_eventually_ge hab hf hα.2 hδ hδ_lo
  obtain ⟨c₂, hc₂, Q₂, _, hhi⟩ :=
    rationalPointCount_Icc_eventually_le hab hf hα.2 hδ hδ_lo
  refine ⟨c₁, c₂, hc₁, hc₂, max Q₁ Q₂, hQ₁.trans (le_max_left Q₁ Q₂), fun Q hQ ↦
    ⟨hlo Q ((le_max_left Q₁ Q₂).trans hQ), hhi Q ((le_max_right Q₁ Q₂).trans hQ)⟩⟩

/-- Upper asymptotic bound in the Strong Oscillation Principle: for a strongly uniformly
oscillating function `f : ℝ → ℝ` with exponent `γ` on a compact order-connected interval `I ⊆ ℝ`
with nonempty interior, `α ∈ (0, (1 - γ) / γ)`, and a schedule `δ : ℕ → ℝ` with
`δ Q ∈ (0, 1 / 4]` (`Q ≥ 1`) and `Q ^ (-α) = O(δ Q)`, the rational point count satisfies
`rationalPointCount f I (δ Q) Q = O((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞`. -/
theorem rationalPointCount_isBigO_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I γ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - γ) / γ)) {δ : ℕ → ℝ}
    (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    (fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =O[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) := by
  obtain ⟨_, c₂, _, _, Q₀, hQ₀, hbounds⟩ :=
    rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn hK hO hI hf hα hδ hδ_lo
  refine Asymptotics.IsBigO.of_bound c₂ ?_
  filter_upwards [Filter.eventually_ge_atTop Q₀] with Q hQ
  have hQ1 : 1 ≤ Q := hQ₀.trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hδ_pos : 0 < δ Q := (hδ Q hQ1).1
  have hrhs_nonneg : 0 ≤ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact (hbounds Q hQ).2

/-- Lower asymptotic bound in the Strong Oscillation Principle: for a strongly uniformly
oscillating function `f : ℝ → ℝ` with exponent `γ` on a compact order-connected interval `I ⊆ ℝ`
with nonempty interior, `α ∈ (0, (1 - γ) / γ)`, and a schedule `δ : ℕ → ℝ` with
`δ Q ∈ (0, 1 / 4]` (`Q ≥ 1`) and `Q ^ (-α) = O(δ Q)`, the rational point count satisfies
`(δ Q / Q) ^ γ * Q ^ 3 = O(rationalPointCount f I (δ Q) Q)` as `Q → ∞`. -/
theorem isBigO_rationalPointCount_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I γ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - γ) / γ)) {δ : ℕ → ℝ}
    (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) =O[Filter.atTop]
      (fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) := by
  obtain ⟨c₁, _, hc₁, _, Q₀, hQ₀, hbounds⟩ :=
    rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn hK hO hI hf hα hδ hδ_lo
  refine Asymptotics.IsBigO.of_bound c₁⁻¹ ?_
  filter_upwards [Filter.eventually_ge_atTop Q₀] with Q hQ
  have hQ1 : 1 ≤ Q := hQ₀.trans hQ
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hδ_pos : 0 < δ Q := (hδ Q hQ1).1
  have hlhs_nonneg : 0 ≤ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (le_inv_mul_iff₀ hc₁).mpr (hbounds Q hQ).1

/-- **Strong Oscillation Principle**: let `f : ℝ → ℝ` be strongly uniformly oscillating with
exponent `γ` on a compact order-connected interval `I ⊆ ℝ` with nonempty interior, let
`α ∈ (0, (1 - γ) / γ)`, and let `δ : ℕ → ℝ` satisfy `δ Q ∈ (0, 1 / 4]` for `Q ≥ 1` and
`Q ^ (-α) = O(δ Q)` as `Q → ∞`. Then the Area Heuristic holds in the sense that
`rationalPointCount f I (δ Q) Q = Θ((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞`. -/
theorem rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I γ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - γ) / γ)) {δ : ℕ → ℝ}
    (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    (fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) :=
  ⟨rationalPointCount_isBigO_of_isStronglyUniformlyOscillatingOn hK hO hI hf hα hδ hδ_lo,
    isBigO_rationalPointCount_of_isStronglyUniformlyOscillatingOn hK hO hI hf hα hδ hδ_lo⟩

/-- Closed-interval specialization of the Strong Oscillation Principle on `[a, b]` (`a < b`). -/
theorem rationalPointCount_Icc_isTheta_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) γ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - γ) / γ)) {δ : ℕ → ℝ}
    (hδ : ∀ Q ≥ 1, δ Q ∈ Set.Ioc 0 (1 / 4))
    (hδ_lo : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ) :
    (fun Q : ℕ ↦ (rationalPointCount f (Set.Icc a b) (δ Q) Q : ℝ)) =Θ[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) :=
  rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn isCompact_Icc
    Set.ordConnected_Icc (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab) hf hα hδ hδ_lo

/-- Explicit global-constant formulation of the Strong Oscillation Principle: if `f : ℝ → ℝ` is
strongly uniformly oscillating with exponent `γ` on a compact order-connected interval `I ⊆ ℝ`
with nonempty interior, `α ∈ (0, (1 - γ) / γ)`, `δ : ℕ → ℝ` takes values in `(0, 1 / 4]`, and
`c * Q ^ (-α) ≤ δ Q` holds for all `Q ≥ 1` with `c > 0`, then `rationalPointCount f I (δ Q) Q` has
asymptotic order `Θ((δ Q / Q) ^ γ * Q ^ 3)` as `Q → ∞` and satisfies explicit eventual two-sided
positive-constant bounds against `(δ Q / Q) ^ γ * Q ^ 3`. -/
theorem rationalPointCount_asymp_of_forall_rpow_le {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I γ) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 ((1 - γ) / γ)) {δ : ℕ → ℝ}
    (hδ : ∀ Q, δ Q ∈ Set.Ioc 0 (1 / 4)) {c : ℝ} (hc : 0 < c)
    (hδ_lo : ∀ Q : ℕ, 1 ≤ Q → c * (Q : ℝ) ^ (-α) ≤ δ Q) :
    ((fun Q : ℕ ↦ (rationalPointCount f I (δ Q) Q : ℝ)) =Θ[Filter.atTop]
      (fun Q : ℕ ↦ (δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3)) ∧
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ Q₀ ≥ 1, ∀ Q ≥ Q₀,
      c₁ * ((δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) ≤
        (rationalPointCount f I (δ Q) Q : ℝ) ∧
      (rationalPointCount f I (δ Q) Q : ℝ) ≤
        c₂ * ((δ Q / (Q : ℝ)) ^ γ * (Q : ℝ) ^ 3) := by
  have hBigO : (fun Q : ℕ ↦ (Q : ℝ) ^ (-α)) =O[Filter.atTop] δ := by
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hrpow_nonneg : 0 ≤ (Q : ℝ) ^ (-α) := Real.rpow_nonneg hQ_pos.le (-α)
    have hδ_nonneg : 0 ≤ δ Q := (mul_nonneg hc.le hrpow_nonneg).trans (hδ_lo Q hQ)
    rw [Real.norm_of_nonneg hrpow_nonneg, Real.norm_of_nonneg hδ_nonneg]
    exact (le_inv_mul_iff₀ hc).mpr (hδ_lo Q hQ)
  exact ⟨rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn hK hO hI hf hα
      (fun Q _ ↦ hδ Q) hBigO,
    rationalPointCount_bounds_of_isStronglyUniformlyOscillatingOn hK hO hI hf hα
      (fun Q _ ↦ hδ Q) hBigO⟩

/-- Every strongly uniformly oscillating function `f : ℝ → ℝ` with exponent `γ` on a compact
order-connected interval `I ⊆ ℝ` with nonempty interior satisfies the Oscillation Principle
`OscillationPrincipleFor f I γ`. -/
theorem oscillationPrincipleFor_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {γ : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I γ) :
    OscillationPrincipleFor f I γ := by
  rw [oscillationPrincipleFor_iff]
  have hγ : γ ∈ Set.Ioo 0 1 := (isStronglyUniformlyOscillatingOn_iff.mp hf).1
  have hsub_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  let α : ℝ := (1 - γ) / (2 * γ)
  have hα_pos : 0 < α := div_pos hsub_pos (mul_pos two_pos hγ.1)
  have hα_lt : α < (1 - γ) / γ :=
    div_lt_div_of_pos_left hsub_pos hγ.1 (by linarith [hγ.1])
  exact ⟨α, hα_pos, fun δ hδ hδ_lo ↦
    rationalPointCount_isTheta_of_isStronglyUniformlyOscillatingOn hK hO hI hf
      ⟨hα_pos, hα_lt⟩ hδ hδ_lo⟩

/-- Every strongly uniformly oscillating function `f : ℝ → ℝ` with exponent `γ` on a nondegenerate
closed interval `[a, b]` (`a < b`) satisfies `OscillationPrincipleFor f (Set.Icc a b) γ`. -/
theorem oscillationPrincipleFor_Icc_of_isStronglyUniformlyOscillatingOn {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) {γ : ℝ} (hf : IsStronglyUniformlyOscillatingOn f (Set.Icc a b) γ) :
    OscillationPrincipleFor f (Set.Icc a b) γ :=
  oscillationPrincipleFor_of_isStronglyUniformlyOscillatingOn isCompact_Icc Set.ordConnected_Icc
    (by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr hab) hf

end Papers.arxiv_2609_16377

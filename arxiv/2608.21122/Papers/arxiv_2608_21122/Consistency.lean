module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_21122.Algorithm
public import Papers.arxiv_2608_21122.ContinuumKernel
public import Papers.arxiv_2608_21122.Contrast
public import Papers.arxiv_2608_21122.DiscreteToolkit
public import Papers.arxiv_2608_21122.PopulationConstants
public import Papers.arxiv_2608_21122.SampleTransfer
public import Papers.arxiv_2608_21122.WindowLocalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consistency of Look-Ahead Binary Segmentation (LABS)

This module formalizes the universal noise threshold, ordered change-point localization
combinatorics, dimensionless node tracking constants and overall localization scale $C_\star$,
deterministic recursion tracking across the admissible threshold band, and asymptotic consistency
of LABS in the continuous piecewise-linear triangular-array model with sub-Gaussian errors.

## Main declarations

- `labsThreshold`, `labsThreshold_def`: universal threshold $\Theta \sigma \sqrt{8 \log n}$.
- `orderEmbOfFin_univ_fin`, `min'_max'_of_orderEmbOfFin_localized`, `orderEmbOfFin_of_localized`,
  `localized_singleton`, `localized_union`: ordered localization combinatorics.
- `retestLocConst`, `nodeLocConst`, `treeTransferZero`, `treeTransferLip`, `nodeTrackingConst`,
  `trackingStarConst`, `nodeTrackingConst_root`, `nodeTrackingConst_nonneg`,
  `nodeTrackingConst_children`, `le_trackingStarConst`: node tracking constants $K_v$ and $C_\star$.
- `labs_tracks_recursion_uniform`, `labs_tracks_recursion`, `labs_uniform_threshold_band`,
  `labs_uniform_threshold_band_null`: deterministic recursion tracking on $E_n$.
- `eventually_exists_piecewiseLinear_signal`, `labs_consistency_trackingStarConst`,
  `labs_consistency`, `labs_consistency_null`, `labs_consistency_of_any`: asymptotic consistency.

## Source correspondence

Formalizes Section 4.3 (`\eqref{eq:threshold}`, Theorem 4.1 `\ref{thm:labs_consistency}`) and
Supplement Sections S3.3--S3.4 (Definition S3.2 `\ref{def:radii}`, Proposition S3.1
`\ref{prop:track_prop}`, Section S3.4 `\ref{sup:thmproof}`, Remark S3.2 `\ref{rem:uniformlam}`)
of Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open scoped Topology

section ThresholdAndOrdering

/-- Universal logarithmic detection threshold $\lambda_n = \Theta \sigma \sqrt{8 \log n}$ for
Look-Ahead Binary Segmentation. -/
def labsThreshold (Θ : ℝ) (σ : NNReal) (n : ℕ) : ℝ :=
  Θ * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ))

/-- Definitional unfolding lemma for `labsThreshold`. -/
theorem labsThreshold_def (Θ : ℝ) (σ : NNReal) (n : ℕ) :
    labsThreshold Θ σ n = Θ * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) := by rfl

/-- On `Finset.univ : Finset (Fin N)`, `Finset.orderEmbOfFin` is the identity map. -/
theorem orderEmbOfFin_univ_fin (N : ℕ)
    (h : (Finset.univ : Finset (Fin N)).card = N := Finset.card_fin N) (j : Fin N) :
    (Finset.univ : Finset (Fin N)).orderEmbOfFin h j = j :=
  (congr_fun (Finset.orderEmbOfFin_unique h (fun x ↦ Finset.mem_univ x) strictMono_id) j).symm

/-- Endpoint (`min'` and `max'`) localization bounds inherited from index-wise ordered
localization via `Finset.orderEmbOfFin`. -/
theorem min'_max'_of_orderEmbOfFin_localized {N n : ℕ} {q : Fin N → ℝ} {B : ℝ}
    {V : Finset (Fin N)} {S : Finset ℕ} (hcard : S.card = V.card)
    (hloc : ∀ i : Fin V.card,
      |(S.orderEmbOfFin hcard i : ℝ) -
        (triangularKink q n (V.orderEmbOfFin rfl i) : ℝ)| ≤ B)
    (hS : S.Nonempty) (hV : V.Nonempty) :
    |(S.min' hS : ℝ) - (triangularKink q n (V.min' hV) : ℝ)| ≤ B ∧
      |(S.max' hS : ℝ) - (triangularKink q n (V.max' hV) : ℝ)| ≤ B := by
  have hz : 0 < V.card := Finset.card_pos.mpr hV
  exact ⟨by simpa only [Finset.orderEmbOfFin_zero hcard hz,
      Finset.orderEmbOfFin_zero (s := V) rfl hz] using hloc ⟨0, hz⟩,
    by simpa only [Finset.orderEmbOfFin_last hcard hz, Finset.orderEmbOfFin_last (s := V) rfl hz]
      using hloc ⟨V.card - 1, Nat.sub_lt hz Nat.zero_lt_one⟩⟩

/-- When $2 C_\star \bar r_n + 1 < \delta_{\min} n$, any enumeration $g : \mathrm{Fin}\,|V| \to
\mathbb{N}$ of $S$ whose $i$-th value lies within $C_\star \bar r_n$ of the $i$-th sorted kink
$\tau_{j_i}$ is strictly increasing, coincides with `S.orderEmbOfFin`, and transfers localization
to all sorted elements as well as `min'` and `max'`. -/
theorem orderEmbOfFin_of_localized {N n : ℕ} {q : Fin N → ℝ} {Cstar : ℝ}
    (hq : StrictMono q) {V : Finset (Fin N)} {S : Finset ℕ}
    (hsep : 2 * Cstar * rBar n + 1 < deltaMin q * (n : ℝ))
    {g : Fin V.card → ℕ} (hS_eq : S = Finset.univ.image g)
    (hloc : ∀ i : Fin V.card,
      |(g i : ℝ) - (triangularKink q n (V.orderEmbOfFin rfl i) : ℝ)| ≤ Cstar * rBar n) :
    StrictMono g ∧
      ∃ hcard : S.card = V.card,
        (∀ i : Fin V.card, S.orderEmbOfFin hcard i = g i) ∧
        (∀ i : Fin V.card,
          |(S.orderEmbOfFin hcard i : ℝ) -
            (triangularKink q n (V.orderEmbOfFin rfl i) : ℝ)| ≤ Cstar * rBar n) ∧
        (∀ (hS : S.Nonempty) (hV : V.Nonempty),
          |(S.min' hS : ℝ) - (triangularKink q n (V.min' hV) : ℝ)| ≤ Cstar * rBar n ∧
            |(S.max' hS : ℝ) - (triangularKink q n (V.max' hV) : ℝ)| ≤ Cstar * rBar n) := by
  have hg_mono : StrictMono g := by
    intro i₁ i₂ hi
    have hCr_nn : 0 ≤ Cstar * rBar n := (abs_nonneg _).trans (hloc i₁)
    have hδn_gt1 : 1 < deltaMin q * (n : ℝ) := by linarith
    have hn_pos_nat : 0 < n := by
      by_contra hn0; rw [show n = 0 by omega, Nat.cast_zero, mul_zero] at hδn_gt1; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hδ_pos : 0 < deltaMin q := by nlinarith
    set j₁ := V.orderEmbOfFin rfl i₁; set j₂ := V.orderEmbOfFin rfl i₂
    have hj : j₁ < j₂ := (V.orderEmbOfFin rfl).strictMono hi
    have hτ₁_le : (triangularKink q n j₁ : ℝ) ≤ q j₁ * (n : ℝ) := by
      rw [triangularKink_def]
      exact Nat.floor_le (mul_nonneg (hδ_pos.le.trans (deltaMin_le_first hq j₁)) hn_pos.le)
    have hτ₂_gt : q j₂ * (n : ℝ) - 1 < (triangularKink q n j₂ : ℝ) := by
      rw [triangularKink_def]; exact Nat.sub_one_lt_floor (q j₂ * (n : ℝ))
    have hq_gap := mul_le_mul_of_nonneg_right (deltaMin_le_sub hq hj) hn_pos.le
    exact Nat.cast_lt.mp (by linarith [(abs_le.mp (hloc i₁)).2, (abs_le.mp (hloc i₂)).1] :
      (g i₁ : ℝ) < (g i₂ : ℝ))
  have hcard : S.card = V.card := by
    rw [hS_eq, Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hg_eq : g = ⇑(S.orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun x ↦ hS_eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ x)) hg_mono
  have hord_eq : ∀ i : Fin V.card, S.orderEmbOfFin hcard i = g i :=
    fun i ↦ (congr_fun hg_eq i).symm
  have hord_loc : ∀ i : Fin V.card,
      |(S.orderEmbOfFin hcard i : ℝ) -
        (triangularKink q n (V.orderEmbOfFin rfl i) : ℝ)| ≤ Cstar * rBar n :=
    fun i ↦ (hord_eq i).symm ▸ hloc i
  exact ⟨hg_mono, hcard, hord_eq, hord_loc,
    fun hS hV ↦ min'_max'_of_orderEmbOfFin_localized hcard hord_loc hS hV⟩

private lemma orderEmbOfFin_singleton_cast {α : Type*} [LinearOrder α] (a : α) {k : ℕ}
    (h : ({a} : Finset α).card = k) (i : Fin k) :
    Finset.orderEmbOfFin {a} h i = a := by
  have h1 : Finset.orderEmbOfFin {a} h i =
      Finset.orderEmbOfFin {a} (Finset.card_singleton a)
        (Fin.cast (h.symm.trans (Finset.card_singleton a)) i) := by
    simp [Finset.orderEmbOfFin_apply]
  rw [h1, Finset.orderEmbOfFin_singleton]

/-- Ordered localization of a singleton estimate $\{b\}$ to a singleton kink set $\{j^*\}$. -/
theorem localized_singleton {N n : ℕ} {q : Fin N → ℝ} {Cstar : ℝ} {jstar : Fin N} {b : ℕ}
    (hb : |(b : ℝ) - (triangularKink q n jstar : ℝ)| ≤ Cstar * rBar n) :
    ∃ hcard : ({b} : Finset ℕ).card = ({jstar} : Finset (Fin N)).card,
      ∀ i : Fin ({jstar} : Finset (Fin N)).card,
        |(Finset.orderEmbOfFin {b} hcard i : ℝ) -
          (triangularKink q n (Finset.orderEmbOfFin {jstar} rfl i) : ℝ)| ≤ Cstar * rBar n := by
  refine ⟨by simp, fun i ↦ ?_⟩
  rw [orderEmbOfFin_singleton_cast b _ i, orderEmbOfFin_singleton_cast jstar rfl i]
  exact hb

/-- Ordered localization of a union $S_1 \cup S_2$ to a strictly separated kink union
$V_1 \cup V_2$ when $2 C_\star \bar r_n + 1 < \delta_{\min} n$. -/
theorem localized_union {N n : ℕ} {q : Fin N → ℝ} {Cstar : ℝ}
    (hq : StrictMono q) (hsep : 2 * Cstar * rBar n + 1 < deltaMin q * (n : ℝ))
    {V₁ V₂ : Finset (Fin N)} (hord : ∀ j₁ ∈ V₁, ∀ j₂ ∈ V₂, j₁ < j₂)
    {S₁ S₂ : Finset ℕ}
    (h₁ : ∃ hcard₁ : S₁.card = V₁.card,
      ∀ i : Fin V₁.card,
        |(S₁.orderEmbOfFin hcard₁ i : ℝ) -
          (triangularKink q n (V₁.orderEmbOfFin rfl i) : ℝ)| ≤ Cstar * rBar n)
    (h₂ : ∃ hcard₂ : S₂.card = V₂.card,
      ∀ i : Fin V₂.card,
        |(S₂.orderEmbOfFin hcard₂ i : ℝ) -
          (triangularKink q n (V₂.orderEmbOfFin rfl i) : ℝ)| ≤ Cstar * rBar n) :
    ∃ hcard : (S₁ ∪ S₂).card = (V₁ ∪ V₂).card,
      ∀ i : Fin (V₁ ∪ V₂).card,
        |((S₁ ∪ S₂).orderEmbOfFin hcard i : ℝ) -
          (triangularKink q n ((V₁ ∪ V₂).orderEmbOfFin rfl i) : ℝ)| ≤ Cstar * rBar n := by
  obtain ⟨hcard₁, hloc₁⟩ := h₁; obtain ⟨hcard₂, hloc₂⟩ := h₂
  have hdisj : Disjoint V₁ V₂ :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ lt_irrefl j (hord j hj₁ j hj₂)
  have hVcard : (V₁ ∪ V₂).card = V₁.card + V₂.card := Finset.card_union_of_disjoint hdisj
  let eV : Fin (V₁ ∪ V₂).card → Fin N := fun i ↦
    if hi : i.1 < V₁.card then V₁.orderEmbOfFin rfl ⟨i.1, hi⟩
    else V₂.orderEmbOfFin rfl ⟨i.1 - V₁.card, by omega⟩
  have heV_mem : ∀ i, eV i ∈ V₁ ∪ V₂ := fun i ↦ by
    dsimp only [eV]; by_cases hi : i.1 < V₁.card
    · rw [dite_eq_left hi]; exact Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ _)
    · rw [dite_eq_right hi]; exact Finset.mem_union_right _ (Finset.orderEmbOfFin_mem _ _ _)
  have heV_mono : StrictMono eV := by
    intro a b hab; dsimp only [eV]; by_cases ha : a.1 < V₁.card
    · rw [dite_eq_left ha]; by_cases hb : b.1 < V₁.card
      · rw [dite_eq_left hb]; exact (V₁.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
      · rw [dite_eq_right hb]
        exact hord _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
    · have hb : ¬ b.1 < V₁.card := by simp only [Fin.lt_def] at hab; omega
      rw [dite_eq_right ha, dite_eq_right hb]
      exact (V₂.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by
        simp only [Fin.lt_def] at hab; omega))
  have heV_eq : eV = ⇑((V₁ ∪ V₂).orderEmbOfFin rfl) :=
    Finset.orderEmbOfFin_unique rfl heV_mem heV_mono
  let g : Fin (V₁ ∪ V₂).card → ℕ := fun i ↦
    if hi : i.1 < V₁.card then S₁.orderEmbOfFin hcard₁ ⟨i.1, hi⟩
    else S₂.orderEmbOfFin hcard₂ ⟨i.1 - V₁.card, by omega⟩
  have hS_eq : S₁ ∪ S₂ = Finset.univ.image g := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (hx₁ | hx₂)
      · have hm : x ∈ Set.range (S₁.orderEmbOfFin hcard₁) := by
          rw [Finset.range_orderEmbOfFin]; exact hx₁
        obtain ⟨k, rfl⟩ := hm
        exact ⟨⟨k.1, by omega⟩, by dsimp only [g]; rw [dite_eq_left k.2]⟩
      · have hm : x ∈ Set.range (S₂.orderEmbOfFin hcard₂) := by
          rw [Finset.range_orderEmbOfFin]; exact hx₂
        obtain ⟨k, rfl⟩ := hm
        have hk_not : ¬ V₁.card + k.1 < V₁.card := by omega
        refine ⟨⟨V₁.card + k.1, by omega⟩, ?_⟩
        dsimp only [g]; rw [dite_eq_right hk_not]; congr 1; ext; dsimp; omega
    · rintro ⟨i, rfl⟩; dsimp only [g]; by_cases hi : i.1 < V₁.card
      · rw [dite_eq_left hi]; exact Or.inl (Finset.orderEmbOfFin_mem _ _ _)
      · rw [dite_eq_right hi]; exact Or.inr (Finset.orderEmbOfFin_mem _ _ _)
  have hloc : ∀ i : Fin (V₁ ∪ V₂).card,
      |(g i : ℝ) - (triangularKink q n ((V₁ ∪ V₂).orderEmbOfFin rfl i) : ℝ)| ≤
        Cstar * rBar n := fun i ↦ by
    rw [← congr_fun heV_eq i]; dsimp only [g, eV]; by_cases hi : i.1 < V₁.card
    · rw [dite_eq_left hi, dite_eq_left hi]; exact hloc₁ ⟨i.1, hi⟩
    · rw [dite_eq_right hi, dite_eq_right hi]; exact hloc₂ ⟨i.1 - V₁.card, by omega⟩
  obtain ⟨_, hcard, _, hord_loc, _⟩ := orderEmbOfFin_of_localized hq hsep hS_eq hloc
  exact ⟨hcard, hord_loc⟩

end ThresholdAndOrdering

section AsymptoticHelpers

private lemma rBar_le_two_rpow_local {n : ℕ} (hn : 1 ≤ n) :
    rBar n ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  rw [rBar_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hlog hn_pos.le
  have h2 : (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hpow : (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (5 / 4 : ℝ) := by
    calc (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hle : (n : ℝ) ^ (5 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  linarith [show (n : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) =
    4 * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) by ring]

private lemma exists_nat_rBar_le_mul_local (A B c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ A * rBar n + B ≤ c * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * max A 0 + max B 0) / c + 1)
  refine ⟨max 4 (M ^ 4), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : (M : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hn_pos.le]; norm_num
    exact_mod_cast (le_max_right 4 (M ^ 4)).trans hn
  have hc_bound : 2 * max A 0 + max B 0 ≤ c * (n : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [(div_le_iff₀ hc).mp
      (show (2 * max A 0 + max B 0) / c ≤ (n : ℝ) ^ (1 / 4 : ℝ) by linarith)]
  have hA : A * rBar n ≤ max A 0 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (rBar_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (rBar_le_two_rpow_local (by omega)) (le_max_right _ _))
  have hB : B ≤ max B 0 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right _ _)
      (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)))
  have hmul : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc A * rBar n + B ≤ (2 * max A 0 + max B 0) * (n : ℝ) ^ (3 / 4 : ℝ) := by linarith
    _ ≤ (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hc_bound (by positivity)
    _ = c * (n : ℝ) := by rw [mul_assoc, hmul]

private lemma exists_nat_sqrt_log_lt_sqrt (C ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * Real.sqrt (Real.log (n : ℝ)) < ε * Real.sqrt (n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_le_mul_local (max C 0) 0 (ε / 2) (by positivity)
  refine ⟨max n₀ 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbound := (hn₀ n ((le_max_left _ _).trans hn)).2
  rw [add_zero, rBar_def, Real.sqrt_mul hn_pos.le] at hbound
  have hC := mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (Real.log (n : ℝ)))
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul : max C 0 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (n : ℝ) ≤
      (ε / 2) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.mul_self_sqrt hn_pos.le]; linarith
  nlinarith [mul_pos (half_pos hε) hsn]

private lemma unit_mem_noiseGoodEvent {Ω : Type*} {n : ℕ} {σ : NNReal} {ε : ℕ → Ω → ℝ} {ω : Ω}
    (hω : ω ∈ noiseGoodEvent n σ ε) :
    () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ ε t ω) := by
  rw [noiseGoodEvent_def, Set.mem_inter_iff] at hω ⊢
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
  exact hω

end AsymptoticHelpers

section NodeTrackingConstants

private def ValidPopSignal {N : ℕ} (q d : Fin N → ℝ) : Prop :=
  0 < N ∧ PopTerminates q d ∧ PopNonDegenerate q d ∧ StrictMono q ∧
    (∀ j, q j ∈ Set.Ioo 0 1) ∧ (∀ j, d j ≠ 0)

private def NodeTransferAt {N : ℕ} (q d : Fin N → ℝ) (ϰ C₀ CL Cr α β Cstar : ℝ)
    (σ : NNReal) (n s e : ℕ) : Prop :=
  s < e ∧ e ≤ n ∧ (plCandidateSet s e).Nonempty ∧
  ∃ bStar ∈ plCandidateSet s e,
    |(bStar : ℝ) - (n : ℝ) * popArgmax q d α β| ≤ (C₀ + CL * Cstar) * rBar n ∧
    (popMargin q d * popKappa q d / 4) * (n : ℝ) ≤ ((min (bStar - s) (e - bStar) : ℕ) : ℝ) ∧
    (popLambdaMin q d / 4) * Real.sqrt (n : ℝ) ≤
      |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
        (popLiveKinks q α β) s e bStar| ∧
    (7 / 8) * popAmplitude q d α β * Real.sqrt (n : ℝ) ≤
      |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
        (popLiveKinks q α β) s e bStar| ∧
    (∀ b ∈ plCandidateSet s e, Cr * Real.sqrt (n : ℝ) ≤ |(b : ℝ) - (bStar : ℝ)| →
      (ϰ / (32 * popLambdaMax q d)) *
          |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
            (popLiveKinks q α β) s e bStar| *
          (((b : ℝ) - (bStar : ℝ)) / (n : ℝ)) ^ 2 ≤
        |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
            (popLiveKinks q α β) s e bStar| -
          |subsetDiscreteProfile (triangularKink q n) (fun j ↦ d j / (n : ℝ))
            (popLiveKinks q α β) s e b|) ∧
    exteriorSignalStrength d (popLiveKinks q α β) n s e (triangularKink q n) ≤
      (σ : ℝ) * Real.sqrt (Real.log (n : ℝ))

private lemma exists_treeTransferParams {N : ℕ} {q d : Fin N → ℝ} (h : ValidPopSignal q d) :
    ∃ P : ℝ × ℝ × ℝ × (ℝ → ℝ → ℝ),
      0 < P.1 ∧ 0 ≤ P.2.1 ∧ 0 ≤ P.2.2.1 ∧ (∀ α β, 0 ≤ P.2.2.2 α β) ∧
      ∀ α β, (α, β) ∈ popNonemptyNodes q d →
        ∀ (Cstar : ℝ), 0 ≤ Cstar → ∀ (σ : NNReal), 0 < (σ : ℝ) →
          ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar α β s e →
            NodeTransferAt q d P.1 P.2.1 P.2.2.1 (P.2.2.2 α β) α β Cstar σ n s e := by
  classical
  rcases h with ⟨hN, hterm, hnondeg, hq, hq01, hd⟩
  obtain ⟨ϰ, hϰ, ς₀, hς₀, C_L, hCL, hconseq⟩ := popTree_conseq hN hterm hnondeg hq hq01 hd
  have hNE : (popNonemptyNodes q d).Nonempty :=
    ⟨(0, 1), mem_popNonemptyNodes.mpr
      ⟨popTree_mem_root hterm, ⟨⟨0, hN⟩, mem_popLiveKinks.mpr (hq01 ⟨0, hN⟩)⟩⟩⟩
  have hnode : ∀ p : {p // p ∈ popNonemptyNodes q d},
      ∃ Cr ≥ 0, ∃ C0p ≥ 0, ∃ CLp ≥ 0,
        ∀ (Cstar : ℝ), 0 ≤ Cstar → ∀ (σ : NNReal), 0 < (σ : ℝ) →
          ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n Cstar p.1.1 p.1.2 s e →
            NodeTransferAt q d ϰ C0p CLp Cr p.1.1 p.1.2 Cstar σ n s e := by
    rintro ⟨⟨α, β⟩, hp⟩
    obtain ⟨hp_tree, hVne⟩ := mem_popNonemptyNodes.mp hp
    obtain ⟨hα0, hαβ, hβ1⟩ := popTree_bounds hterm hq hd (α, β) hp_tree
    obtain ⟨hInt, hExt⟩ := popKappa_sep_node hterm hq hq01 hp_tree
    obtain ⟨hc_mem, hc_eq⟩ := popArgmax_mem hαβ hq hd hVne
    rw [popProfile_def] at hc_eq
    have hamp_lo : popLambdaMin q d ≤
        |popProfileSubset q d (popLiveKinks q α β) α β (popArgmax q d α β)| := by
      rw [hc_eq]; exact popLambdaMin_le_popAmplitude hp_tree hVne
    have hamp_hi :
        |popProfileSubset q d (popLiveKinks q α β) α β (popArgmax q d α β)| ≤
          popLambdaMax q d := by
      rw [hc_eq]; exact popAmplitude_le_popLambdaMax hp_tree hVne
    obtain ⟨Cr, hCr, C0p, hC0p, CLp, hCLp, htr_win⟩ :=
      transfer_to_sample_window q d hα0 hαβ hβ1 (popKappa_pos (d := d) hq hq01)
        (popKappa_le_len hterm hq hq01 hp_tree hVne).2 (dMin_pos hN hd) (dMin_le_abs d)
        (abs_le_dMax d) hVne hInt hExt (popLambdaMin_pos hN hterm hq hq01 hd)
        (hamp_lo.trans hamp_hi) (popMargin_pos hN hterm hq hq01 hd)
        (popMargin_le_half hterm hq hd) hϰ hς₀ hCL hc_mem hamp_lo hamp_hi
        (popMargin_mul_le hterm hq hd hp_tree hVne) (hconseq α β hp).2
    refine ⟨Cr, hCr, C0p, hC0p, CLp, hCLp, fun Cstar hC σ hσ ↦ ?_⟩
    obtain ⟨n₁, hn₁⟩ := htr_win Cstar hC σ hσ
    obtain ⟨n₂, hn₂⟩ := tracksWindow_right_le (Cstar := Cstar) (α := α) hβ1
    refine ⟨max n₁ n₂, fun n hn s e htr ↦ ?_⟩
    obtain ⟨hse, hcand, bStar, hbStar, h1, h2, h3, h4, h5, h6⟩ :=
      hn₁ n ((le_max_left _ _).trans hn) s e htr
    rw [hc_eq] at h4
    exact ⟨hse, hn₂ n ((le_max_right _ _).trans hn) s e htr, hcand, bStar, hbStar,
      h1, h2, h3, h4, h5, h6⟩
  choose fCr hfCr fC0 hfC0 fCL hfCL hspec using hnode
  have hNE_att : (popNonemptyNodes q d).attach.Nonempty := Finset.attach_nonempty_iff.mpr hNE
  obtain ⟨p₀, hp₀⟩ := id hNE_att
  let C₀ := (popNonemptyNodes q d).attach.sup' hNE_att fC0
  let CL := (popNonemptyNodes q d).attach.sup' hNE_att fCL
  let C_r : ℝ → ℝ → ℝ := fun α β ↦
    if hp : (α, β) ∈ popNonemptyNodes q d then fCr ⟨(α, β), hp⟩ else 0
  refine ⟨(ϰ, C₀, CL, C_r), hϰ, (hfC0 p₀).trans (Finset.le_sup' fC0 hp₀),
    (hfCL p₀).trans (Finset.le_sup' fCL hp₀), fun α β ↦ ?_, fun α β hp Cstar hC σ hσ ↦ ?_⟩
  · dsimp only [C_r]; by_cases hp : (α, β) ∈ popNonemptyNodes q d
    · rw [dite_eq_left hp]; exact hfCr ⟨(α, β), hp⟩
    · rw [dite_eq_right hp]
  · let ps : {p // p ∈ popNonemptyNodes q d} := ⟨(α, β), hp⟩
    have hC0_le : fC0 ps ≤ C₀ := Finset.le_sup' fC0 (Finset.mem_attach _ ps)
    have hCL_le : fCL ps ≤ CL := Finset.le_sup' fCL (Finset.mem_attach _ ps)
    have hCr_eq : C_r α β = fCr ps := dite_eq_left hp
    obtain ⟨n₀, hn₀⟩ := hspec ps Cstar hC σ hσ
    refine ⟨n₀, fun n hn s e htr ↦ ?_⟩
    obtain ⟨hse, he_le, hcand, bStar, hbStar, h1, h2, h3, h4, h5, h6⟩ := hn₀ n hn s e htr
    have hlin_le : (fC0 ps + fCL ps * Cstar) * rBar n ≤ (C₀ + CL * Cstar) * rBar n :=
      mul_le_mul_of_nonneg_right
        (add_le_add hC0_le (mul_le_mul_of_nonneg_right hCL_le hC)) (rBar_nonneg n)
    exact ⟨hse, he_le, hcand, bStar, hbStar, h1.trans hlin_le, h2, h3, h4,
      fun b hb hdist ↦ h5 b hb (hCr_eq ▸ hdist), h6⟩

private def chosenTransferParams {N : ℕ} (q d : Fin N → ℝ) : ℝ × ℝ × ℝ × (ℝ → ℝ → ℝ) :=
  have := Classical.propDecidable
  if h : ValidPopSignal q d then Classical.choose (exists_treeTransferParams h)
  else (1, 0, 0, fun _ _ ↦ 0)

/-- Single-kink localization constant $C_{\mathrm{rt}}$ governing one-kink proposal and look-ahead
re-test windows. -/
def retestLocConst {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) : ℝ :=
  locConst 0 (σ : ℝ) (popKappa q d / 3) sepLowerConst
    (signalStrengthLowerConst * dMin d * (popKappa q d / 2) ^ (3 / 2 : ℝ))

/-- Definitional unfolding lemma for `retestLocConst`. -/
theorem retestLocConst_def {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) :
    retestLocConst q d σ =
      locConst 0 (σ : ℝ) (popKappa q d / 3) sepLowerConst
        (signalStrengthLowerConst * dMin d * (popKappa q d / 2) ^ (3 / 2 : ℝ)) := by rfl

/-- Non-negativity of `retestLocConst`. -/
theorem retestLocConst_nonneg {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) :
    0 ≤ retestLocConst q d σ := le_locConst_left 0 _ _ _ _

/-- Dimensionless baseline continuum-to-sample transfer constant $C'_0$ maximized over non-empty
nodes of $\mathcal{T}(g)$. -/
def treeTransferZero {N : ℕ} (q d : Fin N → ℝ) : ℝ := (chosenTransferParams q d).2.1

/-- Non-negativity of `treeTransferZero`. -/
theorem treeTransferZero_nonneg {N : ℕ} (q d : Fin N → ℝ) : 0 ≤ treeTransferZero q d := by
  classical
  unfold treeTransferZero chosenTransferParams
  by_cases h : ValidPopSignal q d
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_treeTransferParams h)).2.1
  · rw [dite_eq_right h]

/-- Dimensionless Lipschitz tracking amplification constant $C'_L$ maximized over non-empty nodes
of $\mathcal{T}(g)$. -/
def treeTransferLip {N : ℕ} (q d : Fin N → ℝ) : ℝ := (chosenTransferParams q d).2.2.1

/-- Non-negativity of `treeTransferLip`. -/
theorem treeTransferLip_nonneg {N : ℕ} (q d : Fin N → ℝ) : 0 ≤ treeTransferLip q d := by
  classical
  unfold treeTransferLip chosenTransferParams
  by_cases h : ValidPopSignal q d
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_treeTransferParams h)).2.2.1
  · rw [dite_eq_right h]

/-- Node-level localization constant $C_{1,v}$ at population window $(\alpha, \beta)$. -/
def nodeLocConst {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) (α β : ℝ) : ℝ :=
  max (retestLocConst q d σ)
    (locConst ((chosenTransferParams q d).2.2.2 α β) (σ : ℝ) (popMargin q d * popKappa q d / 4)
      ((chosenTransferParams q d).1 / (32 * popLambdaMax q d)) (popLambdaMin q d / 4))

/-- Non-negativity of `nodeLocConst`. -/
theorem nodeLocConst_nonneg {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) (α β : ℝ) :
    0 ≤ nodeLocConst q d σ α β := (retestLocConst_nonneg q d σ).trans (le_max_left _ _)

private def trackWalk {N : ℕ} (q d : Fin N → ℝ) (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ) :
    ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, K, _, _ => K
  | fuel + 1, α₀, β₀, K, α, β =>
    if α = α₀ ∧ β = β₀ then K
    else if (popLiveKinks q α₀ β₀).Nonempty then
      let c := popArgmax q d α₀ β₀
      let K' := max K (C₁ α₀ β₀ + C₀ + CL * K)
      if β ≤ c then trackWalk q d C₁ C₀ CL fuel α₀ c K' α β
      else trackWalk q d C₁ C₀ CL fuel c β₀ K' α β
    else K

private lemma le_trackWalk {N : ℕ} (q d : Fin N → ℝ) (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ) :
    ∀ (fuel : ℕ) (α₀ β₀ K α β : ℝ), K ≤ trackWalk q d C₁ C₀ CL fuel α₀ β₀ K α β
  | 0, _, _, _, _, _ => le_rfl
  | fuel + 1, α₀, β₀, K, α, β => by
    unfold trackWalk
    by_cases h1 : α = α₀ ∧ β = β₀
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]; by_cases h2 : (popLiveKinks q α₀ β₀).Nonempty
      · rw [ite_eq_left h2]; dsimp only; by_cases h3 : β ≤ popArgmax q d α₀ β₀
        · rw [ite_eq_left h3]
          exact (le_max_left _ _).trans (le_trackWalk q d C₁ C₀ CL fuel _ _ _ α β)
        · rw [ite_eq_right h3]
          exact (le_max_left _ _).trans (le_trackWalk q d C₁ C₀ CL fuel _ _ _ α β)
      · rw [ite_eq_right h2]

private lemma trackWalk_self {N : ℕ} (q d : Fin N → ℝ) (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ)
    (fuel : ℕ) (α₀ β₀ K : ℝ) :
    trackWalk q d C₁ C₀ CL fuel α₀ β₀ K α₀ β₀ = K := by
  cases fuel with
  | zero => rfl
  | succ k => unfold trackWalk; exact ite_eq_left ⟨rfl, rfl⟩

private lemma popRun_succ_split {N : ℕ} {q d : Fin N → ℝ} {k : ℕ} {α₀ β₀ : ℝ}
    {S : Finset ℝ} {T : Finset (ℝ × ℝ)} (hV : (popLiveKinks q α₀ β₀).Nonempty)
    (hrun : popRun q d (k + 1) α₀ β₀ = some (S, T)) :
    ∃ L TL R TR, popRun q d k α₀ (popArgmax q d α₀ β₀) = some (L, TL) ∧
      popRun q d k (popArgmax q d α₀ β₀) β₀ = some (R, TR) ∧ T = insert (α₀, β₀) (TL ∪ TR) := by
  have h1 : popRun q d (k + 1) α₀ β₀ = _ := ite_eq_left hV; rw [h1] at hrun; dsimp only at hrun
  cases hL : popRun q d k α₀ (popArgmax q d α₀ β₀) with
  | none => rw [hL] at hrun; simp at hrun
  | some pL =>
      cases hR : popRun q d k (popArgmax q d α₀ β₀) β₀ with
      | none => rw [hL, hR] at hrun; simp at hrun
      | some pR =>
          rcases pL with ⟨L, TL⟩; rcases pR with ⟨R, TR⟩; rw [hL, hR] at hrun; dsimp only at hrun
          exact ⟨L, TL, R, TR, rfl, rfl, by split_ifs at hrun <;> cases hrun <;> rfl⟩

private lemma popRun_bounds_sub {N : ℕ} {q d : Fin N → ℝ} (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) :
    ∀ {fuel : ℕ} {α₀ β₀ : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      α₀ < β₀ → popRun q d fuel α₀ β₀ = some (S, T) →
      ∀ p ∈ T, α₀ ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ β₀ := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hrun; change none = _ at hrun; cases hrun
  | succ k ih =>
      intro α₀ β₀ S T hαβ hrun; by_cases hV : (popLiveKinks q α₀ β₀).Nonempty
      · obtain ⟨L, TL, R, TR, hL, hR, rfl⟩ := popRun_succ_split hV hrun
        have hc := (popArgmax_mem hαβ hq hd hV).1
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hsub
        · exact ⟨le_rfl, hαβ, le_rfl⟩
        · rcases Finset.mem_union.mp hsub with hpL | hpR
          · obtain ⟨h1, h2, h3⟩ := ih hc.1 hL p hpL; exact ⟨h1, h2, h3.trans hc.2.le⟩
          · obtain ⟨h1, h2, h3⟩ := ih hc.2 hR p hpR; exact ⟨hc.1.le.trans h1, h2, h3⟩
      · have he : popRun q d (k + 1) α₀ β₀ = some (∅, {(α₀, β₀)}) := ite_eq_right hV
        rw [he] at hrun; cases hrun; intro p hp
        rw [Finset.mem_singleton.mp hp]; exact ⟨le_rfl, hαβ, le_rfl⟩

private lemma trackWalk_children_of_popRun {N : ℕ} {q d : Fin N → ℝ}
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (C₁ : ℝ → ℝ → ℝ) (C₀ CL : ℝ) :
    ∀ {fuel : ℕ} {α₀ β₀ K : ℝ} {S : Finset ℝ} {T : Finset (ℝ × ℝ)},
      α₀ < β₀ → popRun q d fuel α₀ β₀ = some (S, T) →
      ∀ {α β : ℝ}, (α, β) ∈ T → (popLiveKinks q α β).Nonempty →
        let c := popArgmax q d α β
        let Kv := trackWalk q d C₁ C₀ CL fuel α₀ β₀ K α β
        trackWalk q d C₁ C₀ CL fuel α₀ β₀ K α c = max Kv (C₁ α β + C₀ + CL * Kv) ∧
          trackWalk q d C₁ C₀ CL fuel α₀ β₀ K c β = max Kv (C₁ α β + C₀ + CL * Kv) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hrun; change none = _ at hrun; cases hrun
  | succ k ih =>
      intro α₀ β₀ K S T hαβ₀ hrun α β hmem hV_node
      have hV₀ : (popLiveKinks q α₀ β₀).Nonempty := by
        by_contra hnot
        have he : popRun q d (k + 1) α₀ β₀ = some (∅, {(α₀, β₀)}) := ite_eq_right hnot
        rw [he] at hrun; cases hrun; rw [Finset.mem_singleton] at hmem; cases hmem
        exact hnot hV_node
      obtain ⟨L, TL, R, TR, hL, hR, hTeq⟩ := popRun_succ_split hV₀ hrun
      set c₀ := popArgmax q d α₀ β₀; have hc₀ := (popArgmax_mem hαβ₀ hq hd hV₀).1
      set K' := max K (C₁ α₀ β₀ + C₀ + CL * K); rw [hTeq] at hmem
      rcases Finset.mem_insert.mp hmem with hroot | hsub
      · cases hroot; dsimp only; rw [trackWalk_self]
        refine ⟨?_, ?_⟩
        · conv_lhs => unfold trackWalk
          rw [ite_eq_right (fun h ↦ hc₀.2.ne h.2), ite_eq_left hV₀]; dsimp only
          rw [ite_eq_left (le_refl c₀), trackWalk_self]
        · conv_lhs => unfold trackWalk
          rw [ite_eq_right (fun h ↦ hc₀.1.ne' h.1), ite_eq_left hV₀]; dsimp only
          rw [ite_eq_right (not_le.mpr hc₀.2), trackWalk_self]
      · rcases Finset.mem_union.mp hsub with hpL | hpR
        · obtain ⟨_, hαβ, hβ_le_c0⟩ := popRun_bounds_sub hq hd hc₀.1 hL (α, β) hpL
          set c := popArgmax q d α β; have hc := (popArgmax_mem hαβ hq hd hV_node).1
          have hred : ∀ u v : ℝ, v ≤ c₀ → trackWalk q d C₁ C₀ CL (k + 1) α₀ β₀ K u v =
              trackWalk q d C₁ C₀ CL k α₀ c₀ K' u v := fun u v hvc₀ ↦ by
            conv_lhs => unfold trackWalk
            rw [ite_eq_right (fun h ↦ (hvc₀.trans_lt hc₀.2).ne h.2), ite_eq_left hV₀]
            dsimp only; rw [ite_eq_left hvc₀]
          dsimp only
          rw [hred α β hβ_le_c0, hred α c (hc.2.le.trans hβ_le_c0), hred c β hβ_le_c0]
          exact ih hc₀.1 hL hpL hV_node
        · obtain ⟨hc0_le_α, hαβ, _⟩ := popRun_bounds_sub hq hd hc₀.2 hR (α, β) hpR
          set c := popArgmax q d α β; have hc := (popArgmax_mem hαβ hq hd hV_node).1
          have hred : ∀ u v : ℝ, c₀ < v → u ≠ α₀ → trackWalk q d C₁ C₀ CL (k + 1) α₀ β₀ K u v =
              trackWalk q d C₁ C₀ CL k c₀ β₀ K' u v := fun u v hcv hu ↦ by
            conv_lhs => unfold trackWalk
            rw [ite_eq_right (fun h ↦ hu h.1), ite_eq_left hV₀]
            dsimp only; rw [ite_eq_right (not_le.mpr hcv)]
          dsimp only
          have hα_ne : α ≠ α₀ := (hc₀.1.trans_le hc0_le_α).ne'
          have hc_ne : c ≠ α₀ := (hc₀.1.trans_le (hc0_le_α.trans hc.1.le)).ne'
          rw [hred α β (hc0_le_α.trans_lt hαβ) hα_ne, hred α c (hc0_le_α.trans_lt hc.1) hα_ne,
            hred c β (hc0_le_α.trans_lt hαβ) hc_ne]
          exact ih hc₀.2 hR hpR hV_node

/-- Dimensionless node tracking constant $K_v$ at population window $v = (\alpha, \beta)$,
initialized at $K_{(0, 1)} = 0$ and updated along the population split path. -/
def nodeTrackingConst {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) (α β : ℝ) : ℝ :=
  have := Classical.propDecidable
  if h : PopTerminates q d then
    trackWalk q d (nodeLocConst q d σ) (treeTransferZero q d) (treeTransferLip q d)
      (Classical.choose h) 0 1 0 α β
  else 0

/-- At the root window $(0, 1)$, the dimensionless tracking constant vanishes. -/
@[simp]
theorem nodeTrackingConst_root {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) :
    nodeTrackingConst q d σ 0 1 = 0 := by
  classical
  unfold nodeTrackingConst
  by_cases h : PopTerminates q d
  · rw [dite_eq_left h, trackWalk_self]
  · rw [dite_eq_right h]

/-- Non-negativity $K_v \ge 0$ of every node tracking constant. -/
theorem nodeTrackingConst_nonneg {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) (α β : ℝ) :
    0 ≤ nodeTrackingConst q d σ α β := by
  classical
  unfold nodeTrackingConst
  by_cases h : PopTerminates q d
  · rw [dite_eq_left h]; exact le_trackWalk _ _ _ _ _ _ 0 1 0 α β
  · rw [dite_eq_right h]

/-- Parent-to-child recursion identity for `nodeTrackingConst` at every non-empty node
$(\alpha, \beta) \in \mathcal{T}(g)$. -/
theorem nodeTrackingConst_children {N : ℕ} {q d : Fin N → ℝ} (hterm : PopTerminates q d)
    (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) (σ : NNReal) {α β : ℝ}
    (hmem : (α, β) ∈ popTree q d) (hV : (popLiveKinks q α β).Nonempty) :
    let c := popArgmax q d α β
    let K_next := max (nodeTrackingConst q d σ α β)
      (nodeLocConst q d σ α β + treeTransferZero q d +
        treeTransferLip q d * nodeTrackingConst q d σ α β)
    nodeTrackingConst q d σ α c = K_next ∧ nodeTrackingConst q d σ c β = K_next := by
  classical
  obtain ⟨⟨S, T⟩, hrun⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec hterm)
  have htree_eq : popTree q d = T := by
    have h1 : popTree q d = (Option.get _ (Classical.choose_spec hterm)).2 := dite_eq_left hterm
    rw [h1]; simp only [hrun, Option.get_some]
  rw [htree_eq] at hmem
  have hdef : ∀ u v, nodeTrackingConst q d σ u v =
      trackWalk q d (nodeLocConst q d σ) (treeTransferZero q d) (treeTransferLip q d)
        (Classical.choose hterm) 0 1 0 u v := fun u v ↦ dite_eq_left hterm
  dsimp only; rw [hdef α β, hdef α (popArgmax q d α β), hdef (popArgmax q d α β) β]
  exact trackWalk_children_of_popRun hq hd (nodeLocConst q d σ) (treeTransferZero q d)
    (treeTransferLip q d) zero_lt_one hrun hmem hV

/-- Overall dimensionless localization constant
$C_\star = \max\{\max_{v \in \mathcal{T}(g)} K_v, C_{\mathrm{rt}}\}$, depending only on
$(q, d, \sigma)$. -/
def trackingStarConst {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) : ℝ :=
  if h : (popTree q d).Nonempty then
    max ((popTree q d).sup' h fun p ↦ nodeTrackingConst q d σ p.1 p.2) (retestLocConst q d σ)
  else retestLocConst q d σ

/-- Definitional unfolding lemma for `trackingStarConst`. -/
theorem trackingStarConst_def {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) :
    trackingStarConst q d σ =
      if h : (popTree q d).Nonempty then
        max ((popTree q d).sup' h fun p ↦ nodeTrackingConst q d σ p.1 p.2) (retestLocConst q d σ)
      else retestLocConst q d σ := by rfl

/-- Simultaneous dominance bounds $K_v \le C_\star$ (for all $v \in \mathcal{T}(g)$),
$C_{\mathrm{rt}} \le C_\star$, and $0 \le C_\star$. -/
theorem le_trackingStarConst {N : ℕ} (q d : Fin N → ℝ) (σ : NNReal) :
    (∀ p ∈ popTree q d, nodeTrackingConst q d σ p.1 p.2 ≤ trackingStarConst q d σ) ∧
      retestLocConst q d σ ≤ trackingStarConst q d σ ∧ 0 ≤ trackingStarConst q d σ := by
  have hrt : retestLocConst q d σ ≤ trackingStarConst q d σ := by
    rw [trackingStarConst_def]; by_cases h : (popTree q d).Nonempty
    · rw [dite_eq_left h]; exact le_max_right _ _
    · rw [dite_eq_right h]
  refine ⟨fun p hp ↦ ?_, hrt, (retestLocConst_nonneg q d σ).trans hrt⟩
  rw [trackingStarConst_def, dite_eq_left ⟨p, hp⟩]
  exact (Finset.le_sup' (fun x : ℝ × ℝ ↦ nodeTrackingConst q d σ x.1 x.2) hp).trans
    (le_max_left _ _)

private def MaxContrastDetLoc {N : ℕ} (q d : Fin N → ℝ) (n : ℕ) (σ : NNReal)
    (s e : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ {z : ℕ → ℝ} {f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
    () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
    IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
    (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
    ∀ bHat ∈ plCandidateSet s e,
      (∀ b ∈ plCandidateSet s e,
        linContrast (fun t ↦ f t + z t) s e b ≤ linContrast (fun t ↦ f t + z t) s e bHat) →
      (3 / 4) * popLambdaDet q d * Real.sqrt (n : ℝ) ≤
          linContrast (fun t ↦ f t + z t) s e bHat ∧ P bHat

private lemma node_proposal_localization {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) {α β : ℝ} (hp : (α, β) ∈ popNonemptyNodes q d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e : ℕ, TracksWindow n (nodeTrackingConst q d σ α β) α β s e →
      s < e ∧ e ≤ n ∧ (plCandidateSet s e).Nonempty ∧
      MaxContrastDetLoc q d n σ s e (fun bHat ↦
        |(bHat : ℝ) - (n : ℝ) * popArgmax q d α β| ≤
          (nodeLocConst q d σ α β + treeTransferZero q d +
            treeTransferLip q d * nodeTrackingConst q d σ α β) * rBar n) := by
  classical
  have hvalid : ValidPopSignal q d := ⟨hN, hterm, hnondeg, hq, hq01, hd⟩
  have hP_eq : chosenTransferParams q d = Classical.choose (exists_treeTransferParams hvalid) := by
    unfold chosenTransferParams; exact dite_eq_left hvalid
  have hspec := Classical.choose_spec (exists_treeTransferParams hvalid); rw [← hP_eq] at hspec
  obtain ⟨hϰ, _, _, hCr_all, htr_all⟩ := hspec
  obtain ⟨n₁, hn₁⟩ := htr_all α β hp (nodeTrackingConst q d σ α β)
    (nodeTrackingConst_nonneg q d σ α β) σ hσ
  have hκ := popKappa_pos (d := d) hq hq01; have hϱ₀ := popMargin_pos hN hterm hq hq01 hd
  have hΛmin := popLambdaMin_pos hN hterm hq hq01 hd
  obtain ⟨hp_tree, hVne⟩ := mem_popNonemptyNodes.mp hp
  have hΛmax_pos : 0 < popLambdaMax q d := hΛmin.trans_le
    ((popLambdaMin_le_popAmplitude hp_tree hVne).trans (popAmplitude_le_popLambdaMax hp_tree hVne))
  obtain ⟨n₂, hn₂⟩ := detection_and_localization d (a₀ := popLambdaMin q d / 4)
    (ϰ' := (chosenTransferParams q d).1 / (32 * popLambdaMax q d))
    (ϱ₁ := popMargin q d * popKappa q d / 4) (C_r := (chosenTransferParams q d).2.2.2 α β)
    (abs_le_dMax d) (by positivity) (by positivity) (by positivity) (hCr_all α β) hσ
  have hΛdet_pos := popLambdaDet_pos hN hterm hq hq01 hd
  obtain ⟨n₃, hn₃⟩ := exists_nat_sqrt_log_lt_sqrt (4 * (σ : ℝ)) ((1 / 8) * popLambdaDet q d)
    (by positivity)
  refine ⟨max (max n₁ n₂) (max n₃ 4), fun n hn s e htr ↦ ?_⟩
  obtain ⟨hse, he_le, hcand, bStar, hbStar, hbStar_dist, hmarg, hamp_q, hamp_78, hquad, hext⟩ :=
    hn₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) s e htr
  refine ⟨hse, he_le, hcand, fun {z f θ₁ θ₂} hz hf hd_eq bHat hbHat hbHat_max ↦ ?_⟩
  have hloc := hn₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hz hf hd_eq s e
    he_le (popLiveKinks q α β) bStar hbStar hmarg hamp_q hquad hext bHat hbHat hbHat_max
  have hhat_star : |(bHat : ℝ) - (bStar : ℝ)| ≤ nodeLocConst q d σ α β * rBar n :=
    hloc.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rBar_nonneg n))
  have htri : |(bHat : ℝ) - (n : ℝ) * popArgmax q d α β| ≤
      |(bHat : ℝ) - (bStar : ℝ)| + |(bStar : ℝ) - (n : ℝ) * popArgmax q d α β| := by
    rw [show (bHat : ℝ) - (n : ℝ) * popArgmax q d α β =
      ((bHat : ℝ) - (bStar : ℝ)) + ((bStar : ℝ) - (n : ℝ) * popArgmax q d α β) by ring]
    exact abs_add_le _ _
  have hbStar_dist' : |(bStar : ℝ) - (n : ℝ) * popArgmax q d α β| ≤
      (treeTransferZero q d + treeTransferLip q d * nodeTrackingConst q d σ α β) * rBar n :=
    hbStar_dist
  have hdist_total : |(bHat : ℝ) - (n : ℝ) * popArgmax q d α β| ≤
      (nodeLocConst q d σ α β + treeTransferZero q d +
        treeTransferLip q d * nodeTrackingConst q d σ α β) * rBar n := by
    linarith [htri, hhat_star, hbStar_dist', show nodeLocConst q d σ α β * rBar n +
      (treeTransferZero q d + treeTransferLip q d * nodeTrackingConst q d σ α β) * rBar n =
      (nodeLocConst q d σ α β + treeTransferZero q d +
        treeTransferLip q d * nodeTrackingConst q d σ α β) * rBar n by ring]
  have hlow_at := linContrast_ge_subsetDiscreteProfile_sub d hz hf hd_eq he_le hbStar
    (popLiveKinks q α β)
  have hdet_amp := (popLambdaDet_le_popLambdaMin q d).trans
    (popLambdaMin_le_popAmplitude hp_tree hVne)
  have hamp_det := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdet_amp (by norm_num))
    (Real.sqrt_nonneg (n : ℝ))).trans hamp_78
  have h8 : Real.sqrt (8 * Real.log (n : ℝ)) ≤ 3 * Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg _)
  have hnoise_le := mul_le_mul_of_nonneg_left h8 hσ.le
  have hlog_lt := hn₃ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  exact ⟨by linarith [hbHat_max bStar hbStar], hdist_total⟩

end NodeTrackingConstants

section RecursionTracking

private lemma image_max'_eq_of_strictMono {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q)
    {U : Finset (Fin N)} (hU : U.Nonempty) (hUi : (U.image q).Nonempty) :
    (U.image q).max' hUi = q (U.max' hU) := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (Finset.le_max' _ _ (Finset.mem_image_of_mem q (Finset.max'_mem U hU)))
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy; exact hq.monotone (Finset.le_max' U j hj)

private lemma image_min'_eq_of_strictMono {N : ℕ} {q : Fin N → ℝ} (hq : StrictMono q)
    {U : Finset (Fin N)} (hU : U.Nonempty) (hUi : (U.image q).Nonempty) :
    (U.image q).min' hUi = q (U.min' hU) := by
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem q (Finset.min'_mem U hU)))
    (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy; exact hq.monotone (Finset.min'_le U j hj)

private lemma abs_est_sub_mul_q_le {N n : ℕ} {q : Fin N → ℝ} {Cstar : ℝ}
    (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hr1 : (1 : ℝ) ≤ rBar n) {m : ℕ} {j : Fin N}
    (hm : |(m : ℝ) - (triangularKink q n j : ℝ)| ≤ Cstar * rBar n) :
    |(m : ℝ) - (n : ℝ) * q j| ≤ (Cstar + 1) * rBar n := by
  have hle : (triangularKink q n j : ℝ) ≤ q j * (n : ℝ) := by
    rw [triangularKink_def]; exact Nat.floor_le (mul_nonneg (hq01 j).1.le (Nat.cast_nonneg n))
  have hgt : q j * (n : ℝ) - 1 < (triangularKink q n j : ℝ) := by
    rw [triangularKink_def]; exact Nat.sub_one_lt_floor (q j * (n : ℝ))
  have hfl : |(triangularKink q n j : ℝ) - (n : ℝ) * q j| ≤ 1 := by
    rw [mul_comm]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |(m : ℝ) - (n : ℝ) * q j| ≤
      |(m : ℝ) - (triangularKink q n j : ℝ)| + |(triangularKink q n j : ℝ) - (n : ℝ) * q j| := by
    rw [show (m : ℝ) - (n : ℝ) * q j =
      ((m : ℝ) - (triangularKink q n j : ℝ)) +
        ((triangularKink q n j : ℝ) - (n : ℝ) * q j) by ring]
    exact abs_add_le _ _
  linarith [show (Cstar + 1) * rBar n = Cstar * rBar n + rBar n by ring]

private lemma retest_window_tracks {N n : ℕ} {q d : Fin N → ℝ} {Kv Cstar α β : ℝ}
    {s e : ℕ} {L R : Finset ℕ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1)
    (hn4 : 4 ≤ n) (hKv_le : Kv ≤ Cstar) (htr : TracksWindow n Kv α β s e)
    (ihL : ∃ hcardL : L.card = (popLiveKinks q α (popArgmax q d α β)).card,
      ∀ i : Fin (popLiveKinks q α (popArgmax q d α β)).card,
        |(L.orderEmbOfFin hcardL i : ℝ) -
          (triangularKink q n ((popLiveKinks q α (popArgmax q d α β)).orderEmbOfFin rfl i) :
            ℝ)| ≤ Cstar * rBar n)
    (ihR : ∃ hcardR : R.card = (popLiveKinks q (popArgmax q d α β) β).card,
      ∀ i : Fin (popLiveKinks q (popArgmax q d α β) β).card,
        |(R.orderEmbOfFin hcardR i : ℝ) -
          (triangularKink q n ((popLiveKinks q (popArgmax q d α β) β).orderEmbOfFin rfl i) :
            ℝ)| ≤ Cstar * rBar n) :
    TracksWindow n (Cstar + 1) (popRetestLeft q d α β) (popRetestRight q d α β)
      (if hL : L.Nonempty then L.max' hL else s)
      (if hR : R.Nonempty then R.min' hR else e) := by
  have hr1 : (1 : ℝ) ≤ rBar n :=
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))).trans (sqrt_le_rBar (by omega))
  have hKv_c1 : Kv ≤ Cstar + 1 := by linarith
  have htr_u := (TracksWindow_def n Kv α β s e).mp htr
  set VL := popLiveKinks q α (popArgmax q d α β); set VR := popLiveKinks q (popArgmax q d α β) β
  obtain ⟨hcardL, hlocL⟩ := ihL; obtain ⟨hcardR, hlocR⟩ := ihR
  rw [TracksWindow_def]
  have hleft : |((if hL : L.Nonempty then L.max' hL else s : ℕ) : ℝ) -
        (n : ℝ) * popRetestLeft q d α β| ≤ (Cstar + 1) * rBar n ∧
      (popRetestLeft q d α β = 0 → (if hL : L.Nonempty then L.max' hL else s) = 0) := by
    by_cases hL : L.Nonempty
    · have hVL : VL.Nonempty := Finset.card_pos.mp (hcardL ▸ Finset.card_pos.mpr hL)
      have hVLi : (VL.image q).Nonempty := hVL.image q
      rw [dite_eq_left hL, popRetestLeft_def, dite_eq_left hVLi,
        image_max'_eq_of_strictMono hq hVL hVLi]
      exact ⟨abs_est_sub_mul_q_le hq01 hr1
        (min'_max'_of_orderEmbOfFin_localized hcardL hlocL hL hVL).2,
        fun h0 ↦ absurd h0 (hq01 (VL.max' hVL)).1.ne'⟩
    · have hVL_e : VL = ∅ :=
        Finset.card_eq_zero.mp (hcardL.symm.trans (Finset.not_nonempty_iff_eq_empty.mp hL ▸ rfl))
      have hVLi : ¬ (VL.image q).Nonempty := by rw [hVL_e]; simp
      rw [dite_eq_right hL, popRetestLeft_def, dite_eq_right hVLi]
      exact ⟨htr_u.1.trans (mul_le_mul_of_nonneg_right hKv_c1 (rBar_nonneg n)), htr_u.2.2.1⟩
  have hright : |((if hR : R.Nonempty then R.min' hR else e : ℕ) : ℝ) -
        (n : ℝ) * popRetestRight q d α β| ≤ (Cstar + 1) * rBar n ∧
      (popRetestRight q d α β = 1 → (if hR : R.Nonempty then R.min' hR else e) = n) := by
    by_cases hR : R.Nonempty
    · have hVR : VR.Nonempty := Finset.card_pos.mp (hcardR ▸ Finset.card_pos.mpr hR)
      have hVRi : (VR.image q).Nonempty := hVR.image q
      rw [dite_eq_left hR, popRetestRight_def, dite_eq_left hVRi,
        image_min'_eq_of_strictMono hq hVR hVRi]
      exact ⟨abs_est_sub_mul_q_le hq01 hr1
        (min'_max'_of_orderEmbOfFin_localized hcardR hlocR hR hVR).1,
        fun h1 ↦ absurd h1 (hq01 (VR.min' hVR)).2.ne⟩
    · have hVR_e : VR = ∅ :=
        Finset.card_eq_zero.mp (hcardR.symm.trans (Finset.not_nonempty_iff_eq_empty.mp hR ▸ rfl))
      have hVRi : ¬ (VR.image q).Nonempty := by rw [hVR_e]; simp
      rw [dite_eq_right hR, popRetestRight_def, dite_eq_right hVRi]
      exact ⟨htr_u.2.1.trans (mul_le_mul_of_nonneg_right hKv_c1 (rBar_nonneg n)), htr_u.2.2.2⟩
  exact ⟨hleft.1, hright.1, hleft.2, hright.2⟩

private lemma exists_node_step_n0 {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) {α β : ℝ} (hmem : (α, β) ∈ popTree q d) :
    ∃ n_p : ℕ, ∀ n ≥ n_p,
      (popLiveKinks q α β = ∅ → ∀ s e : ℕ, TracksWindow n (nodeTrackingConst q d σ α β) α β s e →
        e ≤ n ∧ ∀ j, (edgeDist s e (triangularKink q n j) : ℝ) ≤
          (trackingStarConst q d σ + 1) * rBar n + 2) ∧
      ((popLiveKinks q α β).Nonempty →
        (∀ s e : ℕ, TracksWindow n (nodeTrackingConst q d σ α β) α β s e →
          s < e ∧ e ≤ n ∧ (plCandidateSet s e).Nonempty ∧
          MaxContrastDetLoc q d n σ s e (fun bHat ↦
            |(bHat : ℝ) - (n : ℝ) * popArgmax q d α β| ≤
                (nodeLocConst q d σ α β + treeTransferZero q d +
                  treeTransferLip q d * nodeTrackingConst q d σ α β) * rBar n ∧
              ∀ jstar : Fin N, popLiveKinks q α β = {jstar} →
                |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤ retestLocConst q d σ * rBar n)) ∧
        (∀ s' e' : ℕ, TracksWindow n (trackingStarConst q d σ + 1)
            (popRetestLeft q d α β) (popRetestRight q d α β) s' e' →
          (popLiveKinks q (popRetestLeft q d α β) (popRetestRight q d α β) = ∅ →
            e' ≤ n ∧ ∀ j, (edgeDist s' e' (triangularKink q n j) : ℝ) ≤
              (trackingStarConst q d σ + 1) * rBar n + 2) ∧
          ((((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty ∨
              ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty) →
            ∀ jstar ∈ popLiveKinks q α β, q jstar = popArgmax q d α β →
              (plCandidateSet s' e').Nonempty ∧
              MaxContrastDetLoc q d n σ s' e' (fun bHat' ↦
                |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤
                  retestLocConst q d σ * rBar n)))) := by
  classical
  obtain ⟨hα0, hαβ, hβ1⟩ := popTree_bounds hterm hq hd (α, β) hmem
  obtain ⟨hInt, hExt⟩ := popKappa_sep_node hterm hq hq01 hmem
  have hκ := popKappa_pos (d := d) hq hq01; have hdU_pos := dMin_pos hN hd
  have hKv_nn := nodeTrackingConst_nonneg q d σ α β
  have hKv_le := (le_trackingStarConst q d σ).1 (α, β) hmem
  have hCstar_nn := (le_trackingStarConst q d σ).2.2
  obtain ⟨n_rt_node, hn_rt_node⟩ :=
    tracksWindow_right_le (Cstar := nodeTrackingConst q d σ α β) (α := α) hβ1
  obtain ⟨n_trk_node, hn_trk_node⟩ := tracking_separates_kinks q d hαβ hκ (dMin_le_abs d)
    (abs_le_dMax d) hKv_nn hα0 hβ1 hInt hExt
  by_cases hV : (popLiveKinks q α β).Nonempty
  · obtain ⟨n_prop, hn_prop⟩ := node_proposal_localization hN hterm hnondeg hq hq01 hd hσ
      (mem_popNonemptyNodes.mpr ⟨hmem, hV⟩)
    have hsing_ex : ∃ n_s : ℕ, ∀ n ≥ n_s, ∀ jstar : Fin N, popLiveKinks q α β = {jstar} →
        ∀ s e : ℕ, TracksWindow n (nodeTrackingConst q d σ α β) α β s e →
        ∀ {z f : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
          () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ z t) →
          IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
          (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) → ∀ bHat ∈ plCandidateSet s e,
            (∀ b ∈ plCandidateSet s e,
              linContrast (fun t ↦ f t + z t) s e b ≤ linContrast (fun t ↦ f t + z t) s e bHat) →
            |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤ retestLocConst q d σ * rBar n := by
      by_cases hsing : ∃ jstar : Fin N, popLiveKinks q α β = {jstar}
      · obtain ⟨j₀, hj₀⟩ := hsing
        obtain ⟨n_s, hn_s⟩ := single_kink_detection_and_localization q d hα0 hαβ hβ1 hκ hdU_pos
          (dMin_le_abs d) (abs_le_dMax d) hj₀ (hInt j₀ (hj₀ ▸ Finset.mem_singleton_self j₀))
          hExt hKv_nn hσ
        refine ⟨n_s, fun n hn jstar hjstar s e htr {z f θ₁ θ₂} hz hf hd_eq bHat hbHat hmax ↦ ?_⟩
        cases Finset.singleton_injective (hjstar.symm.trans hj₀)
        exact ((hn_s n hn s e htr).2.2.2.2 hz hf hd_eq bHat hbHat hmax).2
      · exact ⟨0, fun _ _ jstar hjstar ↦ absurd ⟨jstar, hjstar⟩ hsing⟩
    obtain ⟨n_sing, hn_sing⟩ := hsing_ex
    obtain ⟨⟨hα'0, hα'β', hβ'1⟩, hInt_rt, hExt_rt⟩ :=
      popKappa_sep_retest hterm hq hq01 hd hmem hV
    set α' := popRetestLeft q d α β; set β' := popRetestRight q d α β
    obtain ⟨n_rt_win, hn_rt_win⟩ :=
      tracksWindow_right_le (Cstar := trackingStarConst q d σ + 1) (α := α') hβ'1
    obtain ⟨n_trk_rt, hn_trk_rt⟩ := tracking_separates_kinks q d hα'β' hκ (dMin_le_abs d)
      (abs_le_dMax d) (by linarith : 0 ≤ trackingStarConst q d σ + 1) hα'0 hβ'1 hInt_rt hExt_rt
    have hcaseB_ex : ∃ n_b : ℕ, ∀ n ≥ n_b,
        (((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty ∨
          ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty) →
        ∀ jstar ∈ popLiveKinks q α β, q jstar = popArgmax q d α β →
        ∀ s' e' : ℕ, TracksWindow n (trackingStarConst q d σ + 1) α' β' s' e' →
          (plCandidateSet s' e').Nonempty ∧
          MaxContrastDetLoc q d n σ s' e' (fun bHat' ↦
            |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤ retestLocConst q d σ * rBar n) := by
      by_cases hcb : (((popLiveKinks q α (popArgmax q d α β)).image q).Nonempty ∨
          ((popLiveKinks q (popArgmax q d α β) β).image q).Nonempty) ∧
          ∃ jstar ∈ popLiveKinks q α β, q jstar = popArgmax q d α β
      · obtain ⟨hLR_i, j₀, hj₀, hqj₀⟩ := hcb
        obtain ⟨hw_mem, _, hsing_rt⟩ := popRetest_caseB hterm hq hd hmem hLR_i hj₀ hqj₀
        obtain ⟨n_b, hn_b⟩ := single_kink_detection_and_localization q d hα'0 hα'β' hβ'1 hκ hdU_pos
          (dMin_le_abs d) (abs_le_dMax d) hsing_rt
          (hInt_rt j₀ (hsing_rt ▸ Finset.mem_singleton_self j₀)) hExt_rt
          (by linarith : 0 ≤ trackingStarConst q d σ + 1) hσ
        obtain ⟨hdet_le, hamp_eq, _⟩ := popLambdaDet_le_retest hterm hq hd hw_mem hsing_rt
        refine ⟨max n_b 1, fun n hn _ jstar _ hqjstar s' e' htr' ↦ ?_⟩
        cases hq.injective (hqjstar.trans hqj₀.symm)
        obtain ⟨_, _, hcand', _, hdet_fn⟩ := hn_b n ((le_max_left _ _).trans hn) s' e' htr'
        refine ⟨hcand', fun {z f θ₁ θ₂} hz hf hd_eq bHat' hbHat' hmax' ↦ ?_⟩
        obtain ⟨h34, hdist'⟩ := hdet_fn hz hf hd_eq bHat' hbHat' hmax'
        have h34_det : (3 / 4) * popLambdaDet q d * Real.sqrt (n : ℝ) ≤
            (3 / 4) * |popProfile q d α' β' (q j₀)| * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hamp_eq ▸ hdet_le) (by norm_num)) (Real.sqrt_nonneg _)
        exact ⟨h34_det.trans h34, hdist'⟩
      · exact ⟨0, fun _ _ hLR_i jstar hjstar hqjstar ↦
          absurd ⟨hLR_i, jstar, hjstar, hqjstar⟩ hcb⟩
    obtain ⟨n_caseB, hn_caseB⟩ := hcaseB_ex
    refine ⟨max (max (max n_rt_node n_trk_node) (max n_prop n_sing))
      (max (max n_rt_win n_trk_rt) n_caseB), fun n hn ↦ ?_⟩
    have hml := (le_max_left _ _).trans hn; have hmr := (le_max_right _ _).trans hn
    refine ⟨fun hV0 ↦ absurd hV0 (Finset.nonempty_iff_ne_empty.mp hV), fun _ ↦ ⟨?_, ?_⟩⟩
    · intro s e htr
      have hp_res := hn_prop n (((le_max_left _ _).trans (le_max_right _ _)).trans hml) s e htr
      refine ⟨hp_res.1, hp_res.2.1, hp_res.2.2.1,
        fun {z f θ₁ θ₂} hz hf hd_eq bHat hbHat hmax ↦ ?_⟩
      obtain ⟨h34, hdist_c⟩ := hp_res.2.2.2 hz hf hd_eq bHat hbHat hmax
      exact ⟨h34, hdist_c, fun jstar hjstar ↦
        hn_sing n (((le_max_right _ _).trans (le_max_right _ _)).trans hml)
          jstar hjstar s e htr hz hf hd_eq bHat hbHat hmax⟩
    · intro s' e' htr'
      refine ⟨fun hV_rt_empty ↦ ?_, fun hLR_i jstar hjstar hqjstar ↦
        hn_caseB n ((le_max_right _ _).trans hmr) hLR_i jstar hjstar hqjstar s' e' htr'⟩
      exact ⟨hn_rt_win n (((le_max_left _ _).trans (le_max_left _ _)).trans hmr) s' e' htr',
        fun j ↦ (hn_trk_rt n (((le_max_right _ _).trans (le_max_left _ _)).trans hmr)
          s' e' htr').2.2.2.1 j (by rw [hV_rt_empty]; simp)⟩
  · refine ⟨max n_rt_node n_trk_node,
      fun n hn ↦ ⟨fun hV0 s e htr ↦ ?_, fun hVne ↦ absurd hVne hV⟩⟩
    refine ⟨hn_rt_node n ((le_max_left _ _).trans hn) s e htr, fun j ↦ ?_⟩
    have h1 := (hn_trk_node n ((le_max_right _ _).trans hn) s e htr).2.2.2.1 j (by rw [hV0]; simp)
    have h2 : nodeTrackingConst q d σ α β * rBar n ≤ (trackingStarConst q d σ + 1) * rBar n :=
      mul_le_mul_of_nonneg_right (by linarith [hKv_le]) (rBar_nonneg n)
    linarith

/-- Node-level recursion tracking on the uniform noise event $E_n$, uniformly across all
thresholds $\lambda \in [(1 + \eta)\sigma\sqrt{8 \log n}, \varsigma n^{1/2}]$ for fixed
$\eta > 0$ and $0 < \varsigma < \frac{1}{2} \Lambda_{\mathrm{det}}$: at every node
$(\alpha, \beta) \in \mathcal{T}(g)$ and every window $(s, e]$ tracking it at scale $K_v$,
`labs` returns $|V(\alpha, \beta)|$ change-points localized within $C_\star \bar r_n$ of the
ordered live kinks. -/
theorem labs_tracks_recursion_uniform {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal} {η ς : ℝ}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) (hη : 0 < η) (hς0 : 0 < ς) (hς : ς < (1 / 2) * popLambdaDet q d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin (N + 1) → ℝ}, ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      lam ≤ ς * Real.sqrt (n : ℝ) → ∀ α β : ℝ, (α, β) ∈ popTree q d →
      ∀ s e : ℕ, TracksWindow n (nodeTrackingConst q d σ α β) α β s e →
        let T_hat := labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam
        ∃ hcard : T_hat.card = (popLiveKinks q α β).card, ∀ i : Fin (popLiveKinks q α β).card,
          |(T_hat.orderEmbOfFin hcard i : ℝ) -
            (triangularKink q n ((popLiveKinks q α β).orderEmbOfFin rfl i) : ℝ)| ≤
            trackingStarConst q d σ * rBar n := by
  classical
  set Cstar := trackingStarConst q d σ
  obtain ⟨hKv_le_all, hrt_le, hCstar_nn⟩ := le_trackingStarConst q d σ
  have hnode_all : ∀ p : {p // p ∈ popTree q d}, _ :=
    fun p ↦ exists_node_step_n0 hN hterm hnondeg hq hq01 hd hσ p.2
  choose f_node hf_node using hnode_all
  let n_tree : ℕ := (popTree q d).attach.sup f_node
  obtain ⟨n_sep, hn_sep⟩ := exists_nat_rBar_le_mul_local (2 * Cstar) 2 (deltaMin q)
    (deltaMin_pos hq hq01)
  obtain ⟨n_nodet, hn_nodet⟩ := no_detection_of_small_edgeDist d
    (dBar := dMax d) (Cstar := Cstar + 1) (σ := σ) (abs_le_dMax d) (by linarith) hη hσ
  have hB_ioo : ∀ u v b, b ∈ plCandidateSet u v → u < b ∧ b < v :=
    fun u v _ hb ↦ Finset.mem_Ioo.mp (plCandidateSet_subset_Ioo u v hb)
  refine ⟨max (max n_tree n_sep) n_nodet,
    fun n hn {Ω ε ω f θ₁ θ₂} hω hf hd_eq lam hlam_lo hlam_hi ↦ ?_⟩
  have hz : () ∈ noiseGoodEvent n σ (fun t (_ : Unit) ↦ ε t ω) := unit_mem_noiseGoodEvent hω
  have hn_tree_le : n_tree ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_nodet_le : n_nodet ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hn4, hsep_raw⟩ := hn_sep n (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
  have hsep : 2 * Cstar * rBar n + 1 < deltaMin q * (n : ℝ) := by linarith
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hlam_lt_34 : lam < (3 / 4) * popLambdaDet q d * Real.sqrt (n : ℝ) :=
    hlam_hi.trans_lt (mul_lt_mul_of_pos_right (by linarith [hς0, hς]) hsn_pos)
  refine popTree_induction hterm (fun α β hmem hV0 s e htr ↦ ?_)
    (fun α β hmem hV ihL ihR s e htr ↦ ?_)
  · have hnp : f_node ⟨(α, β), hmem⟩ ≤ n :=
      (Finset.le_sup (f := f_node) (Finset.mem_attach _ ⟨(α, β), hmem⟩)).trans hn_tree_le
    obtain ⟨he_le, hedge⟩ := (hf_node ⟨(α, β), hmem⟩ n hnp).1 hV0 s e htr
    have h_empty := (hn_nodet n hn_nodet_le hz hf hd_eq s e he_le hedge lam hlam_lo).2
    dsimp only
    have h0 : (popLiveKinks q α β).card = 0 := by simp [hV0]
    have hT0 : (labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e lam).card = 0 := by
      change (labs plCandidateSet
        (linContrast (fun t ↦ f t + (fun t (_ : Unit) ↦ ε t ω) t ())) s e lam).card = 0
      simp [h_empty]
    exact ⟨hT0.trans h0.symm, fun i ↦ absurd i.2 (by omega)⟩
  · have hnp : f_node ⟨(α, β), hmem⟩ ≤ n :=
      (Finset.le_sup (f := f_node) (Finset.mem_attach _ ⟨(α, β), hmem⟩)).trans hn_tree_le
    obtain ⟨hprop_step, hrt_step⟩ := (hf_node ⟨(α, β), hmem⟩ n hnp).2 hV
    obtain ⟨_, _, hcand_ne, hprop_max⟩ := hprop_step s e htr
    set C_obs := linContrast (fun t ↦ f t + ε t ω)
    set bHat := leftmostArgmax (plCandidateSet s e) hcand_ne (C_obs s e)
    obtain ⟨h34, hdist_c, hsing_loc⟩ := hprop_max hz hf hd_eq bHat
      (leftmostArgmax_mem _ hcand_ne _) (le_leftmostArgmax _ hcand_ne _)
    have hgt : C_obs s e bHat > lam := hlam_lt_34.trans_le h34
    set c := popArgmax q d α β
    obtain ⟨hα0, hαβ, hβ1⟩ := popTree_bounds hterm hq hd (α, β) hmem
    have hc_ioo := (popArgmax_mem hαβ hq hd hV).1
    obtain ⟨hK_left, hK_right⟩ := nodeTrackingConst_children hterm hq hd σ hmem hV
    have hdist_le_left : |(bHat : ℝ) - (n : ℝ) * c| ≤ nodeTrackingConst q d σ α c * rBar n := by
      rw [hK_left]
      exact hdist_c.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rBar_nonneg n))
    have htr_u := (TracksWindow_def n (nodeTrackingConst q d σ α β) α β s e).mp htr
    have htr_L : TracksWindow n (nodeTrackingConst q d σ α c) α c s bHat := by
      rw [TracksWindow_def]
      exact ⟨htr_u.1.trans (mul_le_mul_of_nonneg_right
        (by rw [hK_left]; exact le_max_left _ _) (rBar_nonneg n)), hdist_le_left, htr_u.2.2.1,
        fun hc1 ↦ absurd hc1 (hc_ioo.2.trans_le hβ1).ne⟩
    have htr_R : TracksWindow n (nodeTrackingConst q d σ c β) c β bHat e := by
      rw [TracksWindow_def]
      exact ⟨by rw [hK_right, ← hK_left]; exact hdist_le_left,
        htr_u.2.1.trans (mul_le_mul_of_nonneg_right
          (by rw [hK_right]; exact le_max_left _ _) (rBar_nonneg n)),
        fun hc0 ↦ absurd hc0 (hα0.trans_lt hc_ioo.1).ne', htr_u.2.2.2⟩
    have hL_ind := ihL s bHat htr_L; have hR_ind := ihR bHat e htr_R
    set L := labs plCandidateSet C_obs s bHat lam; set R := labs plCandidateSet C_obs bHat e lam
    set VL := popLiveKinks q α c; set VR := popLiveKinks q c β
    by_cases hLR : L.Nonempty ∨ R.Nonempty
    · set s' := if hL : L.Nonempty then L.max' hL else s
      set e' := if hR : R.Nonempty then R.min' hR else e
      obtain ⟨hrt_caseA, hrt_caseB⟩ := hrt_step s' e'
        (retest_window_tracks hq hq01 hn4 (hKv_le_all (α, β) hmem) htr hL_ind hR_ind)
      by_cases hcaseB : ∃ jstar ∈ popLiveKinks q α β, q jstar = c
      · obtain ⟨jstar, hjstar, hqjstar⟩ := hcaseB
        have hLR_img : (VL.image q).Nonempty ∨ (VR.image q).Nonempty := by
          rcases hLR with hLne | hRne
          · exact Or.inl ((Finset.card_pos.mp (hL_ind.1 ▸ Finset.card_pos.mpr hLne)).image q)
          · exact Or.inr ((Finset.card_pos.mp (hR_ind.1 ▸ Finset.card_pos.mpr hRne)).image q)
        obtain ⟨hne', hrt_det⟩ := hrt_caseB hLR_img jstar hjstar hqjstar
        set bHat' := leftmostArgmax (plCandidateSet s' e') hne' (C_obs s' e')
        obtain ⟨h34', hdist'⟩ := hrt_det hz hf hd_eq bHat'
          (leftmostArgmax_mem _ hne' _) (le_leftmostArgmax _ hne' _)
        have hlabs_eq := labs_retest_accept plCandidateSet C_obs hB_ioo s e lam hcand_ne hgt hLR
          hne' (hlam_lt_34.trans_le h34')
        have hb'_cstar : |(bHat' : ℝ) - (triangularKink q n jstar : ℝ)| ≤ Cstar * rBar n :=
          hdist'.trans (mul_le_mul_of_nonneg_right hrt_le (rBar_nonneg n))
        have hV_eq : popLiveKinks q α β = (VL ∪ {jstar}) ∪ VR := by
          ext j; simp only [VL, VR, Finset.mem_union, Finset.mem_singleton, mem_popLiveKinks]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
          · rcases lt_trichotomy (q j) c with hlt | heq | hgt
            · exact Or.inl (Or.inl ⟨h1, hlt⟩)
            · exact Or.inl (Or.inr (hq.injective (heq.trans hqjstar.symm)))
            · exact Or.inr ⟨hgt, h2⟩
          · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hc_ioo.2⟩
            · exact mem_popLiveKinks.mp hjstar
            · exact ⟨hc_ioo.1.trans h1, h2⟩
        have hord1 : ∀ j₁ ∈ VL, ∀ j₂ ∈ ({jstar} : Finset (Fin N)), j₁ < j₂ :=
          fun j₁ hj₁ j₂ hj₂ ↦ Finset.mem_singleton.mp hj₂ ▸
            hq.lt_iff_lt.mp (hqjstar.symm ▸ (mem_popLiveKinks.mp hj₁).2)
        have hord2 : ∀ j₁ ∈ VL ∪ {jstar}, ∀ j₂ ∈ VR, j₁ < j₂ := fun j₁ hj₁ j₂ hj₂ ↦ by
          have hqj₁_le : q j₁ ≤ c := by
            rcases Finset.mem_union.mp hj₁ with hjL | hjs
            · exact (mem_popLiveKinks.mp hjL).2.le
            · rw [Finset.mem_singleton.mp hjs, hqjstar]
          exact hq.lt_iff_lt.mp (hqj₁_le.trans_lt (mem_popLiveKinks.mp hj₂).1)
        have hu1 := localized_union hq hsep hord1 hL_ind (localized_singleton hb'_cstar)
        dsimp only; rw [hlabs_eq, hV_eq]; exact localized_union hq hsep hord2 hu1 hR_ind
      · have hcaseA : ∀ j ∈ popLiveKinks q α β, q j ≠ c := fun j hj heq ↦ hcaseB ⟨j, hj, heq⟩
        obtain ⟨he'_le, hedge'⟩ := hrt_caseA (popRetest_caseA_empty hαβ hq hd hV hcaseA)
        have hlt_all' := (hn_nodet n hn_nodet_le hz hf hd_eq s' e' he'_le hedge' lam hlam_lo).1
        have hlabs_eq := labs_retest_reject plCandidateSet C_obs hB_ioo s e lam hcand_ne hgt hLR
          (fun hne' ↦ (hlt_all' _ (leftmostArgmax_mem _ hne' _)).le)
        have hV_eq : popLiveKinks q α β = VL ∪ VR := by
          ext j; simp only [VL, VR, Finset.mem_union, mem_popLiveKinks]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
          · rcases lt_trichotomy (q j) c with hlt | heq | hgt
            · exact Or.inl ⟨h1, hlt⟩
            · exact absurd heq (hcaseA j (mem_popLiveKinks.mpr ⟨h1, h2⟩))
            · exact Or.inr ⟨hgt, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hc_ioo.2⟩
            · exact ⟨hc_ioo.1.trans h1, h2⟩
        have hord : ∀ j₁ ∈ VL, ∀ j₂ ∈ VR, j₁ < j₂ := fun j₁ hj₁ j₂ hj₂ ↦
          hq.lt_iff_lt.mp ((mem_popLiveKinks.mp hj₁).2.trans (mem_popLiveKinks.mp hj₂).1)
        dsimp only; rw [hlabs_eq, hV_eq]; exact localized_union hq hsep hord hL_ind hR_ind
    · obtain ⟨hnL, hnR⟩ := not_or.mp hLR
      have hL_empty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnL
      have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnR
      have hVL_empty : VL = ∅ := Finset.card_eq_zero.mp (hL_ind.1.symm.trans (by simp [hL_empty]))
      have hVR_empty : VR = ∅ := Finset.card_eq_zero.mp (hR_ind.1.symm.trans (by simp [hR_empty]))
      obtain ⟨jstar, hjstar⟩ := hV
      have hV_eq_c : ∀ j ∈ popLiveKinks q α β, q j = c := fun j hj ↦ by
        obtain ⟨h1, h2⟩ := mem_popLiveKinks.mp hj
        rcases lt_trichotomy (q j) c with hlt | heq | hgt
        · have hm : j ∈ VL := mem_popLiveKinks.mpr ⟨h1, hlt⟩; rw [hVL_empty] at hm; simp at hm
        · exact heq
        · have hm : j ∈ VR := mem_popLiveKinks.mpr ⟨hgt, h2⟩; rw [hVR_empty] at hm; simp at hm
      have hV_sing : popLiveKinks q α β = {jstar} := by
        ext j; rw [Finset.mem_singleton]
        exact ⟨fun hj ↦ hq.injective ((hV_eq_c j hj).trans (hV_eq_c jstar hjstar).symm),
          fun heq ↦ heq ▸ hjstar⟩
      have hlabs_eq :=
        labs_of_empty_children plCandidateSet C_obs hB_ioo s e lam hcand_ne hgt hL_empty hR_empty
      have hb_cstar : |(bHat : ℝ) - (triangularKink q n jstar : ℝ)| ≤ Cstar * rBar n :=
        (hsing_loc jstar hV_sing).trans (mul_le_mul_of_nonneg_right hrt_le (rBar_nonneg n))
      dsimp only; rw [hlabs_eq, hV_sing]; exact localized_singleton hb_cstar

/-- Fixed-threshold node-level recursion tracking on the uniform noise event $E_n$: for
$\lambda_n = \Theta \sigma \sqrt{8 \log n}$ with $\Theta > 1$, every window $(s, e]$ tracking a
node $(\alpha, \beta) \in \mathcal{T}(g)$ at scale $K_v$ returns $|V(\alpha, \beta)|$ points
localized within $C_\star \bar r_n$ of the ordered live kinks. -/
theorem labs_tracks_recursion {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal} {Θ : ℝ}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) (hΘ : 1 < Θ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin (N + 1) → ℝ}, ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ α β : ℝ, (α, β) ∈ popTree q d →
      ∀ s e : ℕ, TracksWindow n (nodeTrackingConst q d σ α β) α β s e →
        let T_hat := labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) s e
          (labsThreshold Θ σ n)
        ∃ hcard : T_hat.card = (popLiveKinks q α β).card, ∀ i : Fin (popLiveKinks q α β).card,
          |(T_hat.orderEmbOfFin hcard i : ℝ) -
            (triangularKink q n ((popLiveKinks q α β).orderEmbOfFin rfl i) : ℝ)| ≤
            trackingStarConst q d σ * rBar n := by
  have hΛdet_pos := popLambdaDet_pos hN hterm hq hq01 hd
  set η : ℝ := Θ - 1; set ς : ℝ := (1 / 4) * popLambdaDet q d
  obtain ⟨n₁, hn₁⟩ := labs_tracks_recursion_uniform (η := η) (ς := ς) hN hterm hnondeg hq hq01 hd
    hσ (by dsimp [η]; linarith) (by positivity) (by dsimp [ς]; linarith)
  obtain ⟨n₂, hn₂⟩ := exists_nat_sqrt_log_lt_sqrt (Θ * (σ : ℝ) * Real.sqrt 8) ς (by positivity)
  refine ⟨max n₁ n₂, fun n hn {Ω ε ω f θ₁ θ₂} hω hf hd_eq α β hmem s e htr ↦ ?_⟩
  have hlo : (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ labsThreshold Θ σ n := by
    rw [labsThreshold_def]; dsimp [η]; linarith
  have hhi : labsThreshold Θ σ n ≤ ς * Real.sqrt (n : ℝ) := by
    rw [labsThreshold_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc]
    exact (hn₂ n ((le_max_right _ _).trans hn)).le
  exact hn₁ n ((le_max_left _ _).trans hn) hω hf hd_eq (labsThreshold Θ σ n) hlo hhi α β hmem s e
    htr

/-- Root-window uniform threshold-band consistency on the good noise event $E_n$ for $N \ge 1$:
for all large $n$, every threshold $\lambda \in [(1 + \eta)\sigma\sqrt{8 \log n},
\varsigma n^{1/2}]$ simultaneously recovers all $N$ change-points within $C_\star \bar r_n$. -/
theorem labs_uniform_threshold_band {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal} {η ς : ℝ}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) (hη : 0 < η) (hς0 : 0 < ς) (hς : ς < (1 / 2) * popLambdaDet q d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ}
      {θ₁ θ₂ : Fin (N + 1) → ℝ}, ω ∈ noiseGoodEvent n σ ε →
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      lam ≤ ς * Real.sqrt (n : ℝ) →
        let T_hat := labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam
        ∃ hcard : T_hat.card = N, ∀ j : Fin N,
          |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
            trackingStarConst q d σ * rBar n := by
  obtain ⟨n₀, hn₀⟩ := labs_tracks_recursion_uniform hN hterm hnondeg hq hq01 hd hσ hη hς0 hς
  have hV_univ : popLiveKinks q 0 1 = Finset.univ := by
    ext j; simp only [mem_popLiveKinks, Finset.mem_univ, iff_true]; exact hq01 j
  have hV_card : (popLiveKinks q 0 1).card = N := by
    rw [hV_univ, Finset.card_univ, Fintype.card_fin]
  have hV_ord : ∀ j : Fin N,
      (popLiveKinks q 0 1).orderEmbOfFin rfl (Fin.cast hV_card.symm j) = j := fun j ↦ by
    have hcast_eq : (popLiveKinks q 0 1).orderEmbOfFin rfl (Fin.cast hV_card.symm j) =
        (Finset.univ : Finset (Fin N)).orderEmbOfFin (Finset.card_fin N) j := by
      simp [Finset.orderEmbOfFin_apply, hV_univ]
    rw [hcast_eq, orderEmbOfFin_univ_fin N _ j]
  refine ⟨n₀, fun n hn {Ω ε ω f θ₁ θ₂} hω hf hd_eq lam hlo hhi ↦ ?_⟩
  have htr0 : TracksWindow n (nodeTrackingConst q d σ 0 1) 0 1 0 n := by
    rw [nodeTrackingConst_root]; exact TracksWindow_root n
  obtain ⟨hcard₀, hloc₀⟩ := hn₀ n hn hω hf hd_eq lam hlo hhi 0 1 (popTree_mem_root hterm) 0 n htr0
  dsimp only at hcard₀ hloc₀ ⊢; refine ⟨hcard₀.trans hV_card, fun j ↦ ?_⟩
  have hT_eq : (labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam).orderEmbOfFin
      (hcard₀.trans hV_card) j =
      (labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam).orderEmbOfFin hcard₀
        (Fin.cast hV_card.symm j) := by simp [Finset.orderEmbOfFin_apply]
  have hloc_j := hloc₀ (Fin.cast hV_card.symm j)
  rw [hV_ord j] at hloc_j; rw [hT_eq]; exact hloc_j

/-- Root-window uniform threshold-band consistency on the good noise event $E_n$ in the null
($N = 0$, affine) model: for all large $n$, every threshold $\lambda \ge
(1 + \eta)\sigma\sqrt{8 \log n}$ simultaneously returns $\emptyset$. -/
theorem labs_uniform_threshold_band_null {η : ℝ} {σ : NNReal} (hη : 0 < η) (hσ : 0 < (σ : ℝ)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type*} {ε : ℕ → Ω → ℝ} {ω : Ω} {f : ℕ → ℝ} {θ₁ θ₂ : Fin 1 → ℝ},
      ω ∈ noiseGoodEvent n σ ε → IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
      ∀ lam : ℝ, (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ lam →
      labs plCandidateSet (linContrast (fun t ↦ f t + ε t ω)) 0 n lam = ∅ := by
  obtain ⟨n₀, hn₀⟩ := no_detection_of_affine hη hσ
  exact ⟨n₀, fun n hn {Ω ε ω f θ₁ θ₂} hω hf lam hlam ↦
    (hn₀ n hn (unit_mem_noiseGoodEvent hω) hf 0 n le_rfl lam hlam).2⟩

end RecursionTracking

section AsymptoticConsistency

private lemma second_diff_hinge_sum {N : ℕ} (a₀ a₁ : ℝ) (w : Fin N → ℝ) (τ : Fin N → ℕ)
    (hgap : ∀ i j : Fin N, i < j → τ i + 2 ≤ τ j) (j : Fin N) (hj1 : 1 ≤ τ j) :
    let F : ℕ → ℝ := fun t ↦ a₀ + a₁ * (t : ℝ) + ∑ k : Fin N, w k * hinge (τ k) t
    F (τ j + 1) - 2 * F (τ j) + F (τ j - 1) = w j := by
  intro F
  have hcast_sub : ((τ j - 1 : ℕ) : ℝ) = (τ j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hcast_add : ((τ j + 1 : ℕ) : ℝ) = (τ j : ℝ) + 1 := by push_cast; rfl
  have haff : (a₀ + a₁ * ((τ j + 1 : ℕ) : ℝ)) - 2 * (a₀ + a₁ * (τ j : ℝ)) +
      (a₀ + a₁ * ((τ j - 1 : ℕ) : ℝ)) = 0 := by rw [hcast_sub, hcast_add]; ring
  have hsum : (∑ k : Fin N, w k * hinge (τ k) (τ j + 1)) -
      2 * (∑ k : Fin N, w k * hinge (τ k) (τ j)) + (∑ k : Fin N, w k * hinge (τ k) (τ j - 1)) =
      ∑ k : Fin N, w k *
        (hinge (τ k) (τ j + 1) - 2 * hinge (τ k) (τ j) + hinge (τ k) (τ j - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin : F (τ j + 1) - 2 * F (τ j) + F (τ j - 1) =
      ∑ k : Fin N, w k *
        (hinge (τ k) (τ j + 1) - 2 * hinge (τ k) (τ j) + hinge (τ k) (τ j - 1)) := by
    dsimp only [F]; linarith [haff, hsum]
  have hterm : ∀ k : Fin N,
      w k * (hinge (τ k) (τ j + 1) - 2 * hinge (τ k) (τ j) + hinge (τ k) (τ j - 1)) =
        if k = j then w j else 0 := fun k ↦ by
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · have hk_le := hgap k j hlt
      rw [ite_eq_right hlt.ne, hinge_of_le (by omega), hinge_of_le (by omega),
        hinge_of_le (by omega), hcast_sub, hcast_add]; ring
    · rw [ite_eq_left rfl, hinge_of_lt (by omega), hinge_eq_zero_of_le le_rfl,
        hinge_eq_zero_of_le (by omega), hcast_add]; ring
    · have hj_le := hgap j k hgt
      rw [ite_eq_right hgt.ne', hinge_eq_zero_of_le (by omega), hinge_eq_zero_of_le (by omega),
        hinge_eq_zero_of_le (by omega)]; ring
  rw [hlin, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ j)]

/-- Eventual existence of triangular-array continuous piecewise-linear signals realizing any
prescribed strictly increasing kink fractions $q_j \in (0, 1)$ and non-zero scaled slope jumps
$d_j / n$. -/
theorem eventually_exists_piecewiseLinear_signal {N : ℕ} {q d : Fin N → ℝ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) :
    ∃ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ), ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
        ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ) := by
  classical
  obtain ⟨n₁, hn₁⟩ := exists_nat_rBar_le_mul_local 0 4 (deltaMin q) (deltaMin_pos hq hq01)
  let f : ℕ → ℕ → ℝ := fun n t ↦ ∑ j : Fin N, (d j / (n : ℝ)) * hinge (triangularKink q n j) t
  have hex : ∀ n ≥ n₁, ∃ θ₁ θ₂ : Fin (N + 1) → ℝ,
      IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) θ₁ θ₂ ∧
        ∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ) := fun n hn ↦ by
    obtain ⟨hn4, hδ4_raw⟩ := hn₁ n hn; have hδ4 : (4 : ℝ) ≤ deltaMin q * (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hτ_le : ∀ j : Fin N, (triangularKink q n j : ℝ) ≤ q j * (n : ℝ) := fun j ↦ by
      rw [triangularKink_def]; exact Nat.floor_le (mul_nonneg (hq01 j).1.le hn_pos.le)
    have hτ_gt : ∀ j : Fin N, q j * (n : ℝ) - 1 < (triangularKink q n j : ℝ) := fun j ↦ by
      rw [triangularKink_def]; exact Nat.sub_one_lt_floor _
    have hgap : ∀ i j : Fin N, i < j → triangularKink q n i + 2 ≤ triangularKink q n j := by
      intro i j hij; have hsub := mul_le_mul_of_nonneg_right (deltaMin_le_sub hq hij) hn_pos.le
      exact_mod_cast (by push_cast; linarith [hτ_le i, hτ_gt j] :
        ((triangularKink q n i + 2 : ℕ) : ℝ) ≤ (triangularKink q n j : ℝ))
    have hmono : StrictMono (triangularKink q n) := fun i j hij ↦ by have := hgap i j hij; omega
    have hbounds : ∀ j : Fin N, 1 < triangularKink q n j ∧ triangularKink q n j < n := fun j ↦ by
      have hfirst := mul_le_mul_of_nonneg_right (deltaMin_le_first hq j) hn_pos.le
      have hlast := mul_le_mul_of_nonneg_right (deltaMin_le_one_sub hq j) hn_pos.le
      rw [sub_mul, one_mul] at hlast
      have h1_lt : ((1 : ℕ) : ℝ) < (triangularKink q n j : ℝ) := by push_cast; linarith [hτ_gt j]
      have hn_gt : (triangularKink q n j : ℝ) < (n : ℝ) := by linarith [hτ_le j]
      exact ⟨Nat.cast_lt.mp h1_lt, Nat.cast_lt.mp hn_gt⟩
    obtain ⟨θ₁, θ₂, hpl⟩ := isContinuousPiecewiseLinear_of_affine_add_hinges (f := f n) 0 0
      (fun j ↦ d j / (n : ℝ)) hmono hbounds (fun j ↦ div_ne_zero (hd j) hn_pos.ne')
      (fun t _ _ ↦ by dsimp [f]; ring)
    refine ⟨θ₁, θ₂, hpl, fun j ↦ ?_⟩; obtain ⟨hgt1, hltn⟩ := hbounds j
    have hs1 := second_diff_hinge_sum 0 0 (fun k ↦ d k / (n : ℝ)) (triangularKink q n) hgap j
      (by omega)
    have hs2 := second_diff_hinge_sum (θ₁ 0) (θ₂ 0) (fun k ↦ θ₂ k.succ - θ₂ k.castSucc)
      (triangularKink q n) hgap j (by omega)
    dsimp only at hs1 hs2
    have hf_00 : ∀ t : ℕ, 0 + 0 * (t : ℝ) +
        ∑ k : Fin N, (d k / (n : ℝ)) * hinge (triangularKink q n k) t = f n t :=
      fun t ↦ by dsimp [f]; ring
    rw [hf_00, hf_00, hf_00] at hs1
    rw [← hpl.eq_affine_add_hinges (t := triangularKink q n j + 1) (by omega) (by omega),
      ← hpl.eq_affine_add_hinges (t := triangularKink q n j) (by omega) (by omega),
      ← hpl.eq_affine_add_hinges (t := triangularKink q n j - 1) (by omega) (by omega)] at hs2
    exact hs2.symm.trans hs1
  let θ₁ : ℕ → Fin (N + 1) → ℝ := fun n ↦ if hn : n ≥ n₁ then Classical.choose (hex n hn) else 0
  let θ₂ : ℕ → Fin (N + 1) → ℝ := fun n ↦
    if hn : n ≥ n₁ then Classical.choose (Classical.choose_spec (hex n hn)) else 0
  refine ⟨f, θ₁, θ₂, Filter.eventually_atTop.mpr ⟨n₁, fun n hn ↦ ?_⟩⟩
  rw [show θ₁ n = Classical.choose (hex n hn) from dite_eq_left hn,
    show θ₂ n = Classical.choose (Classical.choose_spec (hex n hn)) from dite_eq_left hn]
  exact Classical.choose_spec (Classical.choose_spec (hex n hn))

private lemma measureReal_le_one_local {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (S : Set Ω) :
    μ.real S ≤ 1 :=
  (MeasureTheory.measureReal_mono (Set.subset_univ S) (MeasureTheory.measure_ne_top μ _)).trans_eq
    MeasureTheory.probReal_univ

/-- Asymptotic consistency of LABS for $N \ge 1$ with the explicit localization constant
$C = \mathrm{trackingStarConst}(q, d, \sigma)$: for independent $\sigma$-sub-Gaussian errors and
threshold $\lambda_n = \Theta \sigma \sqrt{8 \log n}$ ($\Theta > 1$), the probability that LABS
recovers the exact number of kinks $N$ and localizes every change-point within
$C_\star (n \log n)^{1/2}$ converges to $1$. -/
theorem labs_consistency_trackingStarConst {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    (hσ : 0 < (σ : ℝ)) {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    {Θ : ℝ} (hΘ : 1 < Θ) (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ)
    (hf : ∀ᶠ n in Filter.atTop,
      IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
        ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      let T_hat := labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n)
      ∃ hcard : T_hat.card = N, ∀ j : Fin N,
        |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
          trackingStarConst q d σ * rBar n}) Filter.atTop (𝓝 1) := by
  have hΛdet_pos := popLambdaDet_pos hN hterm hq hq01 hd
  set η : ℝ := Θ - 1; set ς : ℝ := (1 / 4) * popLambdaDet q d
  obtain ⟨n₁, hn₁⟩ := labs_uniform_threshold_band (η := η) (ς := ς) hN hterm hnondeg hq hq01 hd hσ
    (by dsimp [η]; linarith) (by positivity) (by dsimp [ς]; linarith)
  obtain ⟨n₂, hn₂⟩ := exists_nat_sqrt_log_lt_sqrt (Θ * (σ : ℝ) * Real.sqrt 8) ς (by positivity)
  have hev_le : ∀ᶠ n in Filter.atTop, μ.real (noiseGoodEvent n σ ε) ≤ μ.real {ω |
      let T_hat := labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n)
      ∃ hcard : T_hat.card = N, ∀ j : Fin N,
        |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤
          trackingStarConst q d σ * rBar n} := by
    filter_upwards [hf, Filter.eventually_ge_atTop (max n₁ n₂)] with n ⟨hf_n, hd_n⟩ hn
    refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (MeasureTheory.measure_ne_top μ _)
    have hlo : (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ labsThreshold Θ σ n := by
      rw [labsThreshold_def]; dsimp [η]; linarith
    have hhi : labsThreshold Θ σ n ≤ ς * Real.sqrt (n : ℝ) := by
      rw [labsThreshold_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), ← mul_assoc]
      exact (hn₂ n ((le_max_right _ _).trans hn)).le
    exact hn₁ n ((le_max_left _ _).trans hn) hω hf_n hd_n (labsThreshold Θ σ n) hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_prob_noiseGoodEvent hindep hsubG)
    tendsto_const_nhds hev_le (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one_local μ _)

/-- Asymptotic change-point consistency of LABS for $N \ge 1$: under population termination and
non-degeneracy, there exists a constant $C \ge 0$ depending only on $(q, d, \sigma)$ such that
for any probability space, independent $\sigma$-sub-Gaussian error sequence, threshold parameter
$\Theta > 1$, and continuous piecewise-linear triangular array with kink fractions $q$ and slope
jumps $d_j / n$, the probability of exact model-size recovery $\hat N = N$ and uniform
$(n \log n)^{1/2}$ change-point localization converges to $1$. -/
theorem labs_consistency {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hN : 0 < N) (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ), ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) → ∀ {Θ : ℝ}, 1 < Θ →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ),
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let T_hat := labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
            (labsThreshold Θ σ n)
          ∃ hcard : T_hat.card = N, ∀ j : Fin N,
            |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) := by
  refine ⟨trackingStarConst q d σ, (le_trackingStarConst q d σ).2.2, ?_⟩
  intro Ω instM μ instP ε hindep hsubG Θ hΘ f θ₁ θ₂ hf
  exact labs_consistency_trackingStarConst hN hterm hnondeg hq hq01 hd hσ μ ε hindep hsubG hΘ f θ₁
    θ₂ hf

/-- Asymptotic null consistency of LABS when $N = 0$ (affine signal): for independent
$\sigma$-sub-Gaussian errors and threshold $\lambda_n = \Theta \sigma \sqrt{8 \log n}$ with
$\Theta > 1$, the probability $\mathbb{P}(\hat N = 0)$ converges to $1$. -/
theorem labs_consistency_null {σ : NNReal} (hσ : 0 < (σ : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun ε μ)
    (hsubG : ∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ)
    {Θ : ℝ} (hΘ : 1 < Θ) (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin 1 → ℝ)
    (hf : ∀ᶠ n in Filter.atTop, IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n)) :
    Filter.Tendsto (fun n ↦ μ.real {ω |
      (labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n)).card = 0}) Filter.atTop (𝓝 1) := by
  set η : ℝ := Θ - 1
  obtain ⟨n₀, hn₀⟩ := labs_uniform_threshold_band_null (η := η) (σ := σ) (by dsimp [η]; linarith)
    hσ
  have hev_le : ∀ᶠ n in Filter.atTop, μ.real (noiseGoodEvent n σ ε) ≤ μ.real {ω |
      (labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
        (labsThreshold Θ σ n)).card = 0} := by
    filter_upwards [hf, Filter.eventually_ge_atTop n₀] with n hf_n hn
    refine MeasureTheory.measureReal_mono (fun ω hω ↦ ?_) (MeasureTheory.measure_ne_top μ _)
    have hlo : (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤ labsThreshold Θ σ n := by
      rw [labsThreshold_def]; dsimp [η]; linarith
    have hempty := hn₀ n hn hω hf_n (labsThreshold Θ σ n) hlo
    change (labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
      (labsThreshold Θ σ n)).card = 0
    rw [hempty, Finset.card_empty]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_prob_noiseGoodEvent hindep hsubG)
    tendsto_const_nhds hev_le (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one_local μ _)

/-- Unified asymptotic consistency of LABS across all $N \in \mathbb{N}$ (covering both $N \ge 1$
and the null regime $N = 0$): under population termination and non-degeneracy, there exists a
constant $C \ge 0$ depending only on $(q, d, \sigma)$ such that the probability of exact
change-point count recovery $\hat N = N$ and uniform $C (n \log n)^{1/2}$ localization of all
change-points converges to $1$. -/
theorem labs_consistency_of_any {N : ℕ} {q d : Fin N → ℝ} {σ : NNReal}
    (hterm : PopTerminates q d) (hnondeg : PopNonDegenerate q d)
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0) (hσ : 0 < (σ : ℝ)) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ] (ε : ℕ → Ω → ℝ), ProbabilityTheory.iIndepFun ε μ →
      (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) → ∀ {Θ : ℝ}, 1 < Θ →
      ∀ (f : ℕ → ℕ → ℝ) (θ₁ θ₂ : ℕ → Fin (N + 1) → ℝ),
        (∀ᶠ n in Filter.atTop,
          IsContinuousPiecewiseLinear (f n) n N (triangularKink q n) (θ₁ n) (θ₂ n) ∧
            ∀ j, θ₂ n j.succ - θ₂ n j.castSucc = d j / (n : ℝ)) →
        Filter.Tendsto (fun n ↦ μ.real {ω |
          let T_hat := labs plCandidateSet (linContrast (fun t ↦ f n t + ε t ω)) 0 n
            (labsThreshold Θ σ n)
          ∃ hcard : T_hat.card = N, ∀ j : Fin N,
            |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n})
          Filter.atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨trackingStarConst q d σ, (le_trackingStarConst q d σ).2.2, ?_⟩
    intro Ω instM μ instP ε hindep hsubG Θ hΘ f θ₁ θ₂ hf
    have hτ_eq : triangularKink q = fun _ ↦ Fin.elim0 := by ext n j; exact j.elim0
    have hf0 : ∀ᶠ n in Filter.atTop,
        IsContinuousPiecewiseLinear (f n) n 0 Fin.elim0 (θ₁ n) (θ₂ n) := by
      filter_upwards [hf] with n ⟨hn, _⟩; rwa [← congr_fun hτ_eq n]
    refine (labs_consistency_null hσ μ ε hindep hsubG hΘ f θ₁ θ₂ hf0).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h0 ↦ ⟨h0, fun j ↦ j.elim0⟩, fun ⟨h0, _⟩ ↦ h0⟩
  · exact labs_consistency hN hterm hnondeg hq hq01 hd hσ

end AsymptoticConsistency

end Papers.arxiv_2608_21122

end

end

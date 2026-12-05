module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Locally bipartite
   subgraphs via multicolor Ramsey numbers", arXiv:2608.02522v2, https://arxiv.org/abs/2608.02522v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_02522.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recursive Odd-Girth Amplification for Multicolor Ramsey Numbers

This module formalizes, under standard Lean axioms, the auxiliary combinatorial constructions and
the recursive odd-girth amplification inequality for multicolor odd-cycle Ramsey numbers:

1. **Recursive amplification parameters**: block size $m = \lceil 2 H \log H \rceil$
   (`coverBlockParam`), coordinate dimension $s = m(m + 1) + 1$ (`coverCoordParam`), palette size
   $t = s \lceil \log H \rceil$ (`paletteCardParam`), and amplified vertex order $N_H$
   (`amplificationOrder`), together with definitional unfolding and threshold bounds.
2. **Coordinate-covering maps**: existence of fixed maps $f, g : [H]^s \to [H]^s$ such that for
   every $x, y \in [H]^s$ there exists a coordinate $d \in [s]$ satisfying $x_d = (f(y))_d$ or
   $y_d = (g(x))_d$ (`exists_coordinate_covering_maps_of_two_le`,
   `exists_coordinate_covering_maps`).
3. **Well-separated palette families**: existence of $t$-uniform palette families
   $\mathcal{P}_j \subseteq \binom{[jt]}{t}$ with pairwise set-difference at least $s$ and explicit
   lower bounds on $|\mathcal{P}_j|$ (`exists_well_separated_palettes_of_two_le`,
   `exists_well_separated_palettes`).
4. **Recursive odd-girth amplification**: starting from an $\mathcal{O}_r$-free $q$-edge-coloring
   of $K_{H+1}$ with $q = a_r(H + 1)$, a $j$-stage block-palette product construction yields an
   $\mathcal{O}_{r+1}$-free $(H t q)$-edge-coloring of $K_{N_H}$, establishing
   $a_{r+1}(N_H) \le H t \, a_r(H + 1)$ (`minOddCycleFreeColors_succ_amplificationOrder_le`,
   `eventually_minOddCycleFreeColors_succ_amplificationOrder_le`).

## Main declarations

- **Recursive parameters**: `coverBlockParam`, `coverBlockParam_def`, `coverCoordParam`,
  `coverCoordParam_def`, `paletteCardParam`, `paletteCardParam_def`, `amplificationOrder`,
  `amplificationOrder_def`, `three_le_coverBlockParam`, `one_le_coverCoordParam`,
  `coverCoordParam_le_paletteCardParam`, `coverCoordParam_lt_paletteCardParam`.
- **Coordinate-covering maps**: `exists_coordinate_covering_maps_of_two_le`,
  `exists_coordinate_covering_maps`.
- **Well-separated palettes**: `exists_well_separated_palettes_of_two_le`,
  `exists_well_separated_palettes`.
- **Recursive odd-girth amplification**: `minOddCycleFreeColors_succ_amplificationOrder_le`,
  `eventually_minOddCycleFreeColors_succ_amplificationOrder_le`.

## Source correspondence

Corresponds to `general.tex`:
- Section 3.1 (`\label{lem:cover}`): `exists_coordinate_covering_maps_of_two_le` and
  `exists_coordinate_covering_maps`.
- Section 3.1 (`\label{lem:palettes}`): `exists_well_separated_palettes_of_two_le` and
  `exists_well_separated_palettes`.
- Section 3.2 (`\label{lem:recursive-amplification}`, `\label{eq:recursion}`):
  `coverBlockParam`, `coverCoordParam`, `paletteCardParam`, `amplificationOrder`,
  `minOddCycleFreeColors_succ_amplificationOrder_le`, and
  `eventually_minOddCycleFreeColors_succ_amplificationOrder_le`.
-/

public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2608_02522

/-! ### 1. Recursive Parameter Definitions and Basic Bounds -/

section Parameters

/-- The coordinate-covering block parameter $m = \lceil 2 H \log H \rceil$. -/
noncomputable def coverBlockParam (H : ℕ) : ℕ :=
  Nat.ceil (2 * (H : ℝ) * Real.log H)

/-- Definitional unfolding of `coverBlockParam`. -/
theorem coverBlockParam_def (H : ℕ) :
    coverBlockParam H = Nat.ceil (2 * (H : ℝ) * Real.log H) := by rfl

/-- The coordinate-covering tuple length $s = m(m + 1) + 1$, where $m = \lceil 2 H \log H \rceil$.
-/
noncomputable def coverCoordParam (H : ℕ) : ℕ :=
  coverBlockParam H * (coverBlockParam H + 1) + 1

/-- Definitional unfolding of `coverCoordParam`. -/
theorem coverCoordParam_def (H : ℕ) :
    coverCoordParam H = coverBlockParam H * (coverBlockParam H + 1) + 1 := by rfl

/-- The palette cardinality parameter $t = s \lceil \log H \rceil$. -/
noncomputable def paletteCardParam (H : ℕ) : ℕ :=
  coverCoordParam H * Nat.ceil (Real.log H)

/-- Definitional unfolding of `paletteCardParam`. -/
theorem paletteCardParam_def (H : ℕ) :
    paletteCardParam H = coverCoordParam H * Nat.ceil (Real.log H) := by rfl

/-- The amplified complete-graph vertex order
$N_H = \left\lceil \frac{(H!)^{t - s}}{s^H (e^2 \lceil \log H \rceil^2)^{s H}} \right\rceil$. -/
noncomputable def amplificationOrder (H : ℕ) : ℕ :=
  Nat.ceil (((Nat.factorial H : ℝ) ^ (paletteCardParam H - coverCoordParam H)) /
    ((coverCoordParam H : ℝ) ^ H *
      (Real.exp 2 * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^ (coverCoordParam H * H)))

/-- Definitional unfolding of `amplificationOrder`. -/
theorem amplificationOrder_def (H : ℕ) :
    amplificationOrder H =
      Nat.ceil (((Nat.factorial H : ℝ) ^ (paletteCardParam H - coverCoordParam H)) /
        ((coverCoordParam H : ℝ) ^ H *
          (Real.exp 2 * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^ (coverCoordParam H * H))) := by rfl

/-- For every `H : ℕ`, `1 ≤ coverCoordParam H`. -/
theorem one_le_coverCoordParam (H : ℕ) : 1 ≤ coverCoordParam H := by
  rw [coverCoordParam_def]; omega

/-- For `2 ≤ H`, `1 ≤ Nat.ceil (Real.log H)`. -/
theorem one_le_ceil_log_of_two_le {H : ℕ} (hH : 2 ≤ H) : 1 ≤ Nat.ceil (Real.log H) := by
  have h2 : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
  exact Nat.ceil_pos.mpr (Real.log_pos (by linarith))

/-- For `3 ≤ H`, `2 ≤ Nat.ceil (Real.log H)` since $e < 3 \le H$. -/
theorem two_le_ceil_log_of_three_le {H : ℕ} (hH : 3 ≤ H) : 2 ≤ Nat.ceil (Real.log H) := by
  suffices hlt : 1 < Nat.ceil (Real.log H) by omega
  rw [Nat.lt_ceil, Nat.cast_one, Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (3 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
  linarith [Real.exp_one_lt_three]

/-- For `2 ≤ H`, `3 ≤ coverBlockParam H` since $2 H \log H \ge 4 \log 2 > 2$. -/
theorem three_le_coverBlockParam {H : ℕ} (hH : 2 ≤ H) : 3 ≤ coverBlockParam H := by
  rw [coverBlockParam_def]
  suffices hlt : 2 < Nat.ceil (2 * (H : ℝ) * Real.log H) by omega
  rw [Nat.lt_ceil]
  have hH_real : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
  have hlog : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH_real
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast; nlinarith

/-- For `2 ≤ H`, `coverCoordParam H ≤ paletteCardParam H`. -/
theorem coverCoordParam_le_paletteCardParam {H : ℕ} (hH : 2 ≤ H) :
    coverCoordParam H ≤ paletteCardParam H := by
  rw [paletteCardParam_def]
  exact Nat.le_mul_of_pos_right (coverCoordParam H) (one_le_ceil_log_of_two_le hH)

/-- For `3 ≤ H`, `coverCoordParam H < paletteCardParam H`. -/
theorem coverCoordParam_lt_paletteCardParam {H : ℕ} (hH : 3 ≤ H) :
    coverCoordParam H < paletteCardParam H := by
  rw [paletteCardParam_def]
  have hs : 1 ≤ coverCoordParam H := one_le_coverCoordParam H
  calc coverCoordParam H = coverCoordParam H * 1 := (mul_one _).symm
    _ < coverCoordParam H * 2 := Nat.mul_lt_mul_of_pos_left (by decide) hs
    _ ≤ coverCoordParam H * Nat.ceil (Real.log H) :=
      Nat.mul_le_mul_left _ (two_le_ceil_log_of_three_le hH)

/-- For `2 ≤ H`, `1 ≤ paletteCardParam H`. -/
theorem one_le_paletteCardParam {H : ℕ} (hH : 2 ≤ H) : 1 ≤ paletteCardParam H :=
  (one_le_coverCoordParam H).trans (coverCoordParam_le_paletteCardParam hH)

end Parameters

/-! ### 2. Coordinate-Covering Maps -/

section CoordinateCovering

private lemma choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n k).symm ▸ Nat.descFactorial_le_pow n k)

private lemma card_avoid_tuple {n₂ H : ℕ} (v : Fin n₂ → Fin H) :
    (Finset.univ.filter (fun w : Fin n₂ → Fin H ↦ ∀ b, w b ≠ v b)).card = (H - 1) ^ n₂ := by
  classical
  let avoid := Finset.univ.filter (fun w : Fin n₂ → Fin H ↦ ∀ b, w b ≠ v b)
  let e : ↥avoid ≃ ∀ b : Fin n₂, {c : Fin H // c ≠ v b} :=
    { toFun := fun w b ↦ ⟨w.1 b, (Finset.mem_filter.mp w.2).2 b⟩
      invFun := fun g ↦
        ⟨fun b ↦ (g b).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ (g b).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  have hterm : ∀ b : Fin n₂, Fintype.card {c : Fin H // c ≠ v b} = H - 1 := fun b ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp [hterm]

private lemma card_badFor_mul_pow {n₁ n₂ H : ℕ} (v : Fin n₂ → Fin H)
    (S : Finset (Fin n₁ → Fin H)) :
    (Finset.univ.filter (fun G : (Fin n₁ → Fin H) → (Fin n₂ → Fin H) ↦
        ∀ u ∈ S, ∀ b : Fin n₂, G u b ≠ v b)).card * H ^ (n₂ * S.card) =
      (H - 1) ^ (n₂ * S.card) * H ^ (n₂ * H ^ n₁) := by
  classical
  let MapSpace := (Fin n₁ → Fin H) → (Fin n₂ → Fin H)
  let avoid := Finset.univ.filter (fun w : Fin n₂ → Fin H ↦ ∀ b, w b ≠ v b)
  let Scompl := (Finset.univ : Finset (Fin n₁ → Fin H)) \ S
  let good := Finset.univ.filter (fun G : MapSpace ↦ ∀ u ∈ S, ∀ b : Fin n₂, G u b ≠ v b)
  let eqv : ↥good ≃ (↥S → ↥avoid) × (↥Scompl → (Fin n₂ → Fin H)) :=
    { toFun := fun ⟨G, hG⟩ ↦
        (fun u ↦ ⟨G u.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2 u.1 u.2⟩⟩, fun u ↦ G u.1)
      invFun := fun ⟨g₁, g₂⟩ ↦
        ⟨fun u ↦ if hu : u ∈ S then (g₁ ⟨u, hu⟩).1 else
          g₂ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu b ↦ by
           dsimp only; split_ifs; exact (Finset.mem_filter.mp (g₁ ⟨u, hu⟩).2).2 b⟩⟩
      left_inv := fun ⟨G, _⟩ ↦ by apply Subtype.ext; funext u; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨g₁, g₂⟩ ↦ by
        apply Prod.ext
        · funext ⟨u, hu⟩; apply Subtype.ext; dsimp only; split_ifs; rfl
        · funext ⟨u, hu⟩
          have hnot : u ∉ S := (Finset.mem_sdiff.mp hu).2
          dsimp only; split_ifs; rfl }
  have hgood : good.card = (H - 1) ^ (n₂ * S.card) * H ^ (n₂ * Scompl.card) := by
    rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, card_avoid_tuple v, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul]
  have htot : Scompl.card + S.card = H ^ n₁ := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin n₁ → Fin H)).card :=
      Finset.card_le_card (Finset.subset_univ S)
    have hsd : Scompl.card = (Finset.univ : Finset (Fin n₁ → Fin H)).card - S.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ S)
    have huniv : (Finset.univ : Finset (Fin n₁ → Fin H)).card = H ^ n₁ := by simp
    omega
  rw [hgood, mul_assoc, ← pow_add, ← mul_add, htot]

private lemma cover_prob_bound {H : ℕ} (hH : 2 ≤ H) :
    let m := coverBlockParam H
    H ^ (2 * m ^ 2 + 3 * m + 2) * (H - 1) ^ (m ^ 2 * (m + 2)) < H ^ (m ^ 2 * (m + 2)) := by
  intro m
  have hm3 : 3 ≤ m := three_le_coverBlockParam hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH_gt1 : (1 : ℝ) < (H : ℝ) := by
    have : (2 : ℝ) ≤ (H : ℝ) := Nat.ofNat_le_cast.mpr hH
    linarith
  have hratio_nonneg : (0 : ℝ) ≤ ((H - 1 : ℕ) : ℝ) / (H : ℝ) := by positivity
  have hratio_eq : ((H - 1 : ℕ) : ℝ) / (H : ℝ) = -(1 / (H : ℝ)) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]; field_simp; ring
  have hstep1 : (((H - 1 : ℕ) : ℝ) / (H : ℝ)) ^ m ≤ ((H : ℝ) ^ 2)⁻¹ := by
    have hexp1 : ((H - 1 : ℕ) : ℝ) / (H : ℝ) ≤ Real.exp (-(1 / (H : ℝ))) :=
      hratio_eq ▸ Real.add_one_le_exp _
    have hexp_m : (((H - 1 : ℕ) : ℝ) / (H : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) / (H : ℝ)) := by
      calc (((H - 1 : ℕ) : ℝ) / (H : ℝ)) ^ m
          ≤ (Real.exp (-(1 / (H : ℝ)))) ^ m := pow_le_pow_left₀ hratio_nonneg hexp1 m
        _ = Real.exp ((m : ℝ) * (-(1 / (H : ℝ)))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-(m : ℝ) / (H : ℝ)) := by ring_nf
    have hm_ge : 2 * (H : ℝ) * Real.log H ≤ (m : ℝ) := Nat.le_ceil _
    have hlog_le : -(m : ℝ) / (H : ℝ) ≤ -(2 * Real.log H) := by
      rw [div_le_iff₀ hH_pos]; linarith
    have hexp_log : Real.exp (-(2 * Real.log H)) = ((H : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_neg, show (2 : ℝ) * Real.log H = (2 : ℕ) * Real.log H by norm_num,
        Real.exp_nat_mul, Real.exp_log hH_pos]
    exact hexp_m.trans ((Real.exp_le_exp.mpr hlog_le).trans_eq hexp_log)
  have hstep2 :
      (((H - 1 : ℕ) : ℝ) / (H : ℝ)) ^ (m ^ 2 * (m + 2)) ≤
        ((H : ℝ) ^ (2 * m ^ 2 + 4 * m))⁻¹ := by
    calc (((H - 1 : ℕ) : ℝ) / (H : ℝ)) ^ (m ^ 2 * (m + 2))
        = ((((H - 1 : ℕ) : ℝ) / (H : ℝ)) ^ m) ^ (m * (m + 2)) := by
          rw [← pow_mul, show m * (m * (m + 2)) = m ^ 2 * (m + 2) by ring]
      _ ≤ (((H : ℝ) ^ 2)⁻¹) ^ (m * (m + 2)) :=
          pow_le_pow_left₀ (pow_nonneg hratio_nonneg m) hstep1 (m * (m + 2))
      _ = ((H : ℝ) ^ (2 * m ^ 2 + 4 * m))⁻¹ := by
          rw [inv_pow, ← pow_mul, show 2 * (m * (m + 2)) = 2 * m ^ 2 + 4 * m by ring]
  have hstep3 :
      ((H : ℝ) ^ (2 * m ^ 2 + 4 * m)) * ((H - 1 : ℕ) : ℝ) ^ (m ^ 2 * (m + 2)) ≤
        (H : ℝ) ^ (m ^ 2 * (m + 2)) := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hstep2
    have hpos4 : (0 : ℝ) < (H : ℝ) ^ (2 * m ^ 2 + 4 * m) := by positivity
    calc ((H : ℝ) ^ (2 * m ^ 2 + 4 * m)) * ((H - 1 : ℕ) : ℝ) ^ (m ^ 2 * (m + 2))
        ≤ ((H : ℝ) ^ (2 * m ^ 2 + 4 * m)) *
            (((H : ℝ) ^ (2 * m ^ 2 + 4 * m))⁻¹ * (H : ℝ) ^ (m ^ 2 * (m + 2))) :=
          mul_le_mul_of_nonneg_left hstep2 hpos4.le
      _ = (H : ℝ) ^ (m ^ 2 * (m + 2)) := by rw [← mul_assoc, mul_inv_cancel₀ hpos4.ne', one_mul]
  have hpow_lt : (H : ℝ) ^ (2 * m ^ 2 + 3 * m + 2) < (H : ℝ) ^ (2 * m ^ 2 + 4 * m) :=
    pow_lt_pow_right₀ hH_gt1 (by omega)
  have hsub_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) ^ (m ^ 2 * (m + 2)) := by
    have : (1 : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    positivity
  exact_mod_cast (mul_lt_mul_of_pos_right hpow_lt hsub_pos).trans_le hstep3

private lemma exists_covering_maps_of_block {H m s : ℕ} (hH : 2 ≤ H)
    (hs_eq : (m + 1) + m ^ 2 = s)
    (hprob : H ^ (2 * m ^ 2 + 3 * m + 2) * (H - 1) ^ (m ^ 2 * (m + 2)) < H ^ (m ^ 2 * (m + 2))) :
    ∃ f g : (Fin s → Fin H) → (Fin s → Fin H),
      ∀ x y : Fin s → Fin H, ∃ d : Fin s, x d = f y d ∨ y d = g x d := by
  classical
  let e : Fin (m + 1) ⊕ Fin (m ^ 2) ≃ Fin s := finSumFinEquiv.trans (finCongr hs_eq)
  let A := Fin (m + 1)
  let B := Fin (m ^ 2)
  let MapSpace := (A → Fin H) → (B → Fin H)
  let badFor (v : B → Fin H) (S : Finset (A → Fin H)) : Finset MapSpace :=
    Finset.univ.filter (fun G : MapSpace ↦ ∀ u ∈ S, ∀ b : B, G u b ≠ v b)
  let subSets : Finset (Finset (A → Fin H)) := Finset.univ.powersetCard (m + 2)
  let bad : Finset MapSpace :=
    Finset.univ.biUnion (fun v : B → Fin H ↦ subSets.biUnion (fun S ↦ badFor v S))
  have hcardM : (Finset.univ : Finset MapSpace).card = H ^ (m ^ 2 * H ^ (m + 1)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  have hbad_lt : bad.card < (Finset.univ : Finset MapSpace).card := by
    have hAcard : (Finset.univ : Finset (A → Fin H)).card = H ^ (m + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hVcard : (Finset.univ : Finset (B → Fin H)).card = H ^ (m ^ 2) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hScard_choices : subSets.card ≤ H ^ ((m + 1) * (m + 2)) := by
      rw [Finset.card_powersetCard, hAcard]
      exact (choose_le_pow (H ^ (m + 1)) (m + 2)).trans_eq (pow_mul H (m + 1) (m + 2)).symm
    have hinner : ∀ v : B → Fin H,
        (subSets.biUnion (fun S ↦ badFor v S)).card * H ^ (m ^ 2 * (m + 2)) ≤
          H ^ ((m + 1) * (m + 2)) * ((H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1))) :=
      fun v ↦ by
        calc (subSets.biUnion (fun S ↦ badFor v S)).card * H ^ (m ^ 2 * (m + 2))
            ≤ (∑ S ∈ subSets, (badFor v S).card) * H ^ (m ^ 2 * (m + 2)) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ S ∈ subSets, (badFor v S).card * H ^ (m ^ 2 * (m + 2)) := Finset.sum_mul _ _ _
          _ = ∑ _S ∈ subSets, (H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1)) :=
              Finset.sum_congr rfl fun S hS ↦ by
                have hSc : S.card = m + 2 := (Finset.mem_powersetCard.mp hS).2
                have hmul := card_badFor_mul_pow v S
                rwa [hSc] at hmul
          _ = subSets.card * ((H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1))) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ H ^ ((m + 1) * (m + 2)) *
                ((H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1))) :=
              Nat.mul_le_mul_right _ hScard_choices
    have houter :
        bad.card * H ^ (m ^ 2 * (m + 2)) ≤
          H ^ (2 * m ^ 2 + 3 * m + 2) * (H - 1) ^ (m ^ 2 * (m + 2)) *
            H ^ (m ^ 2 * H ^ (m + 1)) := by
      calc bad.card * H ^ (m ^ 2 * (m + 2))
          ≤ (∑ v : B → Fin H, (subSets.biUnion (fun S ↦ badFor v S)).card) *
              H ^ (m ^ 2 * (m + 2)) := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ v : B → Fin H,
              (subSets.biUnion (fun S ↦ badFor v S)).card * H ^ (m ^ 2 * (m + 2)) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _v : B → Fin H,
              H ^ ((m + 1) * (m + 2)) *
                ((H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1))) :=
            Finset.sum_le_sum fun v _ ↦ hinner v
        _ = H ^ (m ^ 2) *
              (H ^ ((m + 1) * (m + 2)) *
                ((H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1)))) := by
            rw [Finset.sum_const, smul_eq_mul, hVcard]
        _ = (H ^ (m ^ 2) * H ^ ((m + 1) * (m + 2))) *
              (H - 1) ^ (m ^ 2 * (m + 2)) * H ^ (m ^ 2 * H ^ (m + 1)) := by ring
        _ = H ^ (2 * m ^ 2 + 3 * m + 2) * (H - 1) ^ (m ^ 2 * (m + 2)) *
              H ^ (m ^ 2 * H ^ (m + 1)) := by
            rw [← pow_add, show m ^ 2 + (m + 1) * (m + 2) = 2 * m ^ 2 + 3 * m + 2 by ring]
    have hM_pos : 0 < H ^ (m ^ 2 * H ^ (m + 1)) := Nat.pow_pos (by omega)
    have hstrict := (houter.trans_lt (Nat.mul_lt_mul_of_pos_right hprob hM_pos)).trans_eq
      (mul_comm _ _)
    rw [hcardM]
    exact lt_of_mul_lt_mul_right hstrict (Nat.zero_le _)
  have hexG : ∃ G : MapSpace, G ∉ bad := by
    by_contra! hall
    exact (Finset.card_le_card (fun G _ ↦ hall G)).not_gt hbad_lt
  obtain ⟨G, hG_good⟩ := hexG
  let U (v : B → Fin H) : Finset (A → Fin H) :=
    Finset.univ.filter (fun u ↦ ∀ b : B, G u b ≠ v b)
  have hU_card : ∀ v : B → Fin H, (U v).card ≤ m + 1 := fun v ↦ by
    by_contra! hgt
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    refine hG_good (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ G,
          fun u huS ↦ (Finset.mem_filter.mp (hSU huS)).2⟩⟩⟩)
  let ι (v : B → Fin H) : ↥(U v) ↪ A :=
    (Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe, Fintype.card_fin]; exact hU_card v)).some
  let z₀ : Fin H := ⟨0, by omega⟩
  let F (v : B → Fin H) (a : A) : Fin H :=
    if h : ∃ u : ↥(U v), ι v u = a then h.choose.1 a else z₀
  let f (y : Fin s → Fin H) (d : Fin s) : Fin H :=
    match e.symm d with | .inl a => F (fun b ↦ y (e (.inr b))) a | .inr _ => z₀
  let g (x : Fin s → Fin H) (d : Fin s) : Fin H :=
    match e.symm d with | .inl _ => z₀ | .inr b => G (fun a ↦ x (e (.inl a))) b
  refine ⟨f, g, fun x y ↦ ?_⟩
  let xA : A → Fin H := fun a ↦ x (e (.inl a))
  let yB : B → Fin H := fun b ↦ y (e (.inr b))
  by_cases hhit : ∃ b : B, yB b = G xA b
  · obtain ⟨b, hb⟩ := hhit
    refine ⟨e (.inr b), Or.inr ?_⟩
    simp only [g, e.symm_apply_apply]; exact hb
  · push Not at hhit
    have hxU : xA ∈ U yB :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ xA, fun b hEq ↦ hhit b hEq.symm⟩
    let a : A := ι yB ⟨xA, hxU⟩
    refine ⟨e (.inl a), Or.inl ?_⟩
    simp only [f, e.symm_apply_apply]
    have hex : ∃ u : ↥(U yB), ι yB u = a := ⟨⟨xA, hxU⟩, rfl⟩
    have hF : F yB a = hex.choose.1 a := by dsimp only [F]; split_ifs; rfl
    rw [hF, (ι yB).injective hex.choose_spec]

/-- **Coordinate-covering maps** for all `2 ≤ H`: with $m = \lceil 2 H \log H \rceil$ and
$s = m(m + 1) + 1$, there exist fixed maps $f, g : [H]^s \to [H]^s$ such that for every
$x, y \in [H]^s$, some coordinate $d \in [s]$ satisfies $x_d = (f(y))_d$ or $y_d = (g(x))_d$. -/
theorem exists_coordinate_covering_maps_of_two_le {H : ℕ} (hH : 2 ≤ H) :
    ∃ f g : (Fin (coverCoordParam H) → Fin H) → (Fin (coverCoordParam H) → Fin H),
      ∀ x y : Fin (coverCoordParam H) → Fin H,
        ∃ d : Fin (coverCoordParam H), x d = f y d ∨ y d = g x d :=
  exists_covering_maps_of_block hH (by rw [coverCoordParam_def]; ring) (cover_prob_bound hH)

/-- Asymptotic-threshold formulation of coordinate-covering maps (`∃ H₀, ∀ H ≥ H₀, ...`). -/
theorem exists_coordinate_covering_maps :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      ∃ f g : (Fin (coverCoordParam H) → Fin H) → (Fin (coverCoordParam H) → Fin H),
        ∀ x y : Fin (coverCoordParam H) → Fin H,
          ∃ d : Fin (coverCoordParam H), x d = f y d ∨ y d = g x d :=
  ⟨2, fun _ hH ↦ exists_coordinate_covering_maps_of_two_le hH⟩

end CoordinateCovering

/-! ### 3. Well-Separated Palette Families -/

section WellSeparatedPalettes

private lemma card_shell_eq_choose_mul_choose {n t d : ℕ} {P : Finset (Fin n)}
    (hP : P.card = t) :
    ((Finset.univ.powersetCard t).filter (fun Q ↦ (P \ Q).card = d)).card =
      t.choose d * (n - t).choose d := by
  classical
  let shell := (Finset.univ.powersetCard t).filter (fun Q ↦ (P \ Q).card = d)
  let target := P.powersetCard d ×ˢ (Finset.univ \ P).powersetCard d
  have hbij : shell.card = target.card := by
    refine Finset.card_bij (fun Q _ ↦ (P \ Q, Q \ P)) ?_ ?_ ?_
    · intro Q hQ
      obtain ⟨hQu, hQd⟩ := Finset.mem_filter.mp hQ
      have hQcard : Q.card = t := (Finset.mem_powersetCard.mp hQu).2
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hQd⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ Q)
          (Finset.Subset.refl P), ?_⟩⟩
      rw [Finset.card_sdiff_eq_card_sdiff_iff.mpr (hQcard.trans hP.symm), hQd]
    · intro Q₁ _ Q₂ _ hEq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      have hrec : ∀ R : Finset (Fin n), (P \ (P \ R)) ∪ (R \ P) = R := fun R ↦ by
        ext x; by_cases hxP : x ∈ P <;> simp [hxP]
      rw [← hrec Q₁, ← hrec Q₂, h1, h2]
    · rintro ⟨D₁, D₂⟩ hD
      obtain ⟨hD₁, hD₂⟩ := Finset.mem_product.mp hD
      obtain ⟨hD₁P, hD₁c⟩ := Finset.mem_powersetCard.mp hD₁
      obtain ⟨hD₂cP, hD₂c⟩ := Finset.mem_powersetCard.mp hD₂
      let Q : Finset (Fin n) := (P \ D₁) ∪ D₂
      have hdisj_D₂_P : Disjoint D₂ P := Disjoint.mono_left hD₂cP disjoint_sdiff_self_left
      have hdisj : Disjoint (P \ D₁) D₂ := Disjoint.mono_left Finset.sdiff_subset hdisj_D₂_P.symm
      have hd_le_t : d ≤ t := hD₁c ▸ hP ▸ Finset.card_le_card hD₁P
      have hQcard : Q.card = t := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hD₁P, hP, hD₁c, hD₂c]
        omega
      have hPQ : P \ Q = D₁ := by
        ext x; simp only [Q, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨hxP, hnot⟩ ↦ by_contra fun hxD₁ ↦ hnot (Or.inl ⟨hxP, hxD₁⟩),
          fun hxD₁ ↦ ⟨hD₁P hxD₁, fun h ↦ h.elim (fun ⟨_, hnot⟩ ↦ hnot hxD₁)
            (fun hxD₂ ↦ (Finset.mem_sdiff.mp (hD₂cP hxD₂)).2 (hD₁P hxD₁))⟩⟩
      have hQP : Q \ P = D₂ := by
        ext x; simp only [Q, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hxnotP⟩ ↦ h.elim (fun ⟨hxP, _⟩ ↦ (hxnotP hxP).elim) id,
          fun hxD₂ ↦ ⟨Or.inr hxD₂, (Finset.mem_sdiff.mp (hD₂cP hxD₂)).2⟩⟩
      refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Q, hQcard⟩,
        by rw [hPQ, hD₁c]⟩, Prod.ext hPQ hQP⟩
  have hcompl_card : (Finset.univ \ P).card = n - t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Fintype.card_fin, hP]
  change shell.card = t.choose d * (n - t).choose d
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hP,
    hcompl_card]

private lemma pow_le_choose_mul {j t : ℕ} (hj1 : 1 ≤ j) : j ^ t ≤ (j * t).choose t := by
  suffices hmul : t.factorial * j ^ t ≤ t.factorial * (j * t).choose t from
    Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos t)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_self t,
    Nat.descFactorial_eq_prod_range t t, Nat.descFactorial_eq_prod_range (j * t) t,
    show j ^ t = ∏ _i ∈ Finset.range t, j by rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i hi ↦ ?_
  have hit : i < t := Finset.mem_range.mp hi
  have hij : i ≤ j * i := Nat.le_mul_of_pos_left i hj1
  have hmul_sub : (t - i) * j = j * t - j * i := by rw [Nat.sub_mul, mul_comm t j, mul_comm i j]
  omega

private lemma choose_le_exp_mul_div_pow (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdesc : (d.factorial : ℝ) * (n.choose d : ℝ) ≤ (n : ℝ) ^ d := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n d ▸ Nat.descFactorial_le_pow n d)
  have hexp : (d : ℝ) ^ d ≤ (Real.exp 1) ^ d * (d.factorial : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d
    rwa [div_le_iff₀ hdfac_pos, show Real.exp (d : ℝ) = (Real.exp 1) ^ d by
      rw [← Real.exp_nat_mul, mul_one]] at h1
  rw [div_pow, le_div_iff₀ (pow_pos hd_pos d)]
  calc (n.choose d : ℝ) * (d : ℝ) ^ d
      ≤ (n.choose d : ℝ) * ((Real.exp 1) ^ d * (d.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
    _ = (Real.exp 1) ^ d * ((d.factorial : ℝ) * (n.choose d : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ d * (n : ℝ) ^ d := mul_le_mul_of_nonneg_left hdesc (by positivity)
    _ = (Real.exp 1 * (n : ℝ)) ^ d := (mul_pow _ _ _).symm

private lemma choose_mul_choose_le_pow {H j d : ℕ} (hH : 2 ≤ H) (hj1 : 1 ≤ j)
    (hd : d < coverCoordParam H) :
    let s := coverCoordParam H
    let t := paletteCardParam H
    (t.choose d : ℝ) * (((j - 1) * t).choose d : ℝ) ≤
      (Real.exp 2 * (j : ℝ) * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^ s := by
  intro s t
  let L := Nat.ceil (Real.log H)
  let R : ℝ := Real.exp 2 * (j : ℝ) * (L : ℝ) ^ 2
  have hL1 : 1 ≤ L := one_le_ceil_log_of_two_le hH
  have hR_ge_exp2 : Real.exp 2 ≤ R := by
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
    have hL_real : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL1
      nlinarith
    calc Real.exp 2 = Real.exp 2 * 1 := (mul_one _).symm
      _ ≤ Real.exp 2 * ((j : ℝ) * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hj_real hL_real)
            (Real.exp_nonneg 2)
      _ = R := (mul_assoc _ _ _).symm
  have hR_ge_one : (1 : ℝ) ≤ R := (Real.one_le_exp (by norm_num)).trans hR_ge_exp2
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]; exact one_le_pow₀ hR_ge_one
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have ht_eq : (t : ℝ) = (s : ℝ) * (L : ℝ) := by
      change (paletteCardParam H : ℝ) = (s : ℝ) * (L : ℝ)
      rw [paletteCardParam_def]; push_cast; rfl
    have hc1 : (t.choose d : ℝ) ≤ (Real.exp 1 * (t : ℝ) / (d : ℝ)) ^ d :=
      choose_le_exp_mul_div_pow t hd1
    have hc2 : (((j - 1) * t).choose d : ℝ) ≤
        (Real.exp 1 * ((j : ℝ) * (t : ℝ)) / (d : ℝ)) ^ d := by
      have hcast_le : (((j - 1) * t : ℕ) : ℝ) ≤ (j : ℝ) * (t : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right t (Nat.sub_le j 1)
      refine (choose_le_exp_mul_div_pow ((j - 1) * t) hd1).trans
        (pow_le_pow_left₀ (by positivity) ?_ d)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcast_le (Real.exp_nonneg 1)) hd_pos.le
    have hprod_base :
        (Real.exp 1 * (t : ℝ) / (d : ℝ)) * (Real.exp 1 * ((j : ℝ) * (t : ℝ)) / (d : ℝ)) =
          R * ((s : ℝ) / (d : ℝ)) ^ 2 := by
      have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [ht_eq]; dsimp only [R]
      calc (Real.exp 1 * ((s : ℝ) * (L : ℝ)) / (d : ℝ)) *
              (Real.exp 1 * ((j : ℝ) * ((s : ℝ) * (L : ℝ))) / (d : ℝ))
          = (Real.exp 1 * Real.exp 1) * (j : ℝ) * (L : ℝ) ^ 2 * ((s : ℝ) / (d : ℝ)) ^ 2 := by ring
        _ = Real.exp 2 * (j : ℝ) * (L : ℝ) ^ 2 * ((s : ℝ) / (d : ℝ)) ^ 2 := by rw [hexp2]
    have hsd_pow : ((s : ℝ) / (d : ℝ)) ^ (2 * d) ≤ R ^ (s - d) := by
      have hsd_eq : (s : ℝ) / (d : ℝ) = ((s - d : ℕ) : ℝ) / (d : ℝ) + 1 := by
        rw [Nat.cast_sub hd.le]; field_simp; ring
      have hsd_exp : (s : ℝ) / (d : ℝ) ≤ Real.exp (((s - d : ℕ) : ℝ) / (d : ℝ)) :=
        hsd_eq ▸ Real.add_one_le_exp _
      have hpow_exp : ((s : ℝ) / (d : ℝ)) ^ (2 * d) ≤ (Real.exp 2) ^ (s - d) := by
        calc ((s : ℝ) / (d : ℝ)) ^ (2 * d)
            ≤ (Real.exp (((s - d : ℕ) : ℝ) / (d : ℝ))) ^ (2 * d) :=
              pow_le_pow_left₀ (by positivity) hsd_exp (2 * d)
          _ = Real.exp (((2 * d : ℕ) : ℝ) * (((s - d : ℕ) : ℝ) / (d : ℝ))) :=
              (Real.exp_nat_mul _ (2 * d)).symm
          _ = Real.exp (((s - d : ℕ) : ℝ) * 2) := by congr 1; push_cast; field_simp
          _ = (Real.exp 2) ^ (s - d) := Real.exp_nat_mul 2 (s - d)
      exact hpow_exp.trans (pow_le_pow_left₀ (Real.exp_nonneg 2) hR_ge_exp2 (s - d))
    calc (t.choose d : ℝ) * (((j - 1) * t).choose d : ℝ)
        ≤ (Real.exp 1 * (t : ℝ) / (d : ℝ)) ^ d *
            (Real.exp 1 * ((j : ℝ) * (t : ℝ)) / (d : ℝ)) ^ d :=
          mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
      _ = ((Real.exp 1 * (t : ℝ) / (d : ℝ)) *
            (Real.exp 1 * ((j : ℝ) * (t : ℝ)) / (d : ℝ))) ^ d := (mul_pow _ _ _).symm
      _ = (R * ((s : ℝ) / (d : ℝ)) ^ 2) ^ d := by rw [hprod_base]
      _ = R ^ d * ((s : ℝ) / (d : ℝ)) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
      _ ≤ R ^ d * R ^ (s - d) := mul_le_mul_of_nonneg_left hsd_pow (by positivity)
      _ = R ^ s := by rw [← pow_add, Nat.add_sub_of_le hd.le]

/-- **Well-separated palette families** for all `2 ≤ H` and `1 ≤ j`: with $s = m(m + 1) + 1$ and
$t = s \lceil \log H \rceil$, there exists a family $\mathcal{P} \subseteq \binom{[jt]}{t}$ of
$t$-element palettes with pairwise set-differences of size at least $s$ satisfying both the exact
Gilbert–Varshamov lower bound and the simplified exponential lower bound. -/
theorem exists_well_separated_palettes_of_two_le {H j : ℕ} (hH : 2 ≤ H) (hj1 : 1 ≤ j) :
    let s := coverCoordParam H
    let t := paletteCardParam H
    ∃ palettes : Finset (Finset (Fin (j * t))),
      (∀ P ∈ palettes, P.card = t) ∧
      ((Nat.choose (j * t) t : ℝ) /
          (∑ d ∈ Finset.range s, (Nat.choose t d : ℝ) * (Nat.choose ((j - 1) * t) d : ℝ)) ≤
        (palettes.card : ℝ)) ∧
      (((j : ℝ) ^ t) /
          ((s : ℝ) * (Real.exp 2 * (j : ℝ) * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^ s) ≤
        (palettes.card : ℝ)) ∧
      ∀ P ∈ palettes, ∀ Q ∈ palettes, P ≠ Q → (P \ Q).card = (Q \ P).card ∧ s ≤ (P \ Q).card := by
  classical
  intro s t
  have hs1 : 1 ≤ s := one_le_coverCoordParam H
  let univSets : Finset (Finset (Fin (j * t))) := Finset.univ.powersetCard t
  let sepFams : Finset (Finset (Finset (Fin (j * t)))) :=
    univSets.powerset.filter (fun fam ↦ ∀ P ∈ fam, ∀ Q ∈ fam, P ≠ Q → s ≤ (P \ Q).card)
  have hF_ne : sepFams.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset univSets, by simp⟩⟩
  obtain ⟨palettes, hpal_mem, hpal_max⟩ := Finset.exists_max_image sepFams Finset.card hF_ne
  obtain ⟨hpal_sub, hpal_sep⟩ := Finset.mem_filter.mp hpal_mem
  have hpal_u : palettes ⊆ univSets := Finset.mem_powerset.mp hpal_sub
  have hP_card : ∀ P ∈ palettes, P.card = t := fun P hP ↦
    (Finset.mem_powersetCard.mp (hpal_u hP)).2
  have hpair : ∀ P ∈ palettes, ∀ Q ∈ palettes, P ≠ Q →
      (P \ Q).card = (Q \ P).card ∧ s ≤ (P \ Q).card :=
    fun P hP Q hQ hPQ ↦
      ⟨Finset.card_sdiff_eq_card_sdiff_iff.mpr ((hP_card P hP).trans (hP_card Q hQ).symm),
        hpal_sep P hP Q hQ hPQ⟩
  let ball (P : Finset (Fin (j * t))) := univSets.filter (fun Q ↦ (P \ Q).card < s)
  have hcov : univSets ⊆ palettes.biUnion ball := by
    intro Q hQ
    rw [Finset.mem_biUnion]
    by_contra! hfar
    have hQcard : Q.card = t := (Finset.mem_powersetCard.mp hQ).2
    have hQ_notMem : Q ∉ palettes := fun hQm ↦ by
      have hlt : ¬ (Q \ Q).card < s := fun h ↦ hfar Q hQm (Finset.mem_filter.mpr ⟨hQ, h⟩)
      simp only [Finset.sdiff_self, Finset.card_empty, not_lt] at hlt; omega
    have hins_mem : insert Q palettes ∈ sepFams := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hQ, hpal_u⟩), fun A hA B hB hAB ↦ ?_⟩
      rcases Finset.mem_insert.mp hA with rfl | hA' <;>
        rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact (hAB rfl).elim
      · rw [Finset.card_sdiff_eq_card_sdiff_iff.mpr (hQcard.trans (hP_card B hB').symm)]
        by_contra! hlt; exact hfar B hB' (Finset.mem_filter.mpr ⟨hQ, hlt⟩)
      · by_contra! hlt; exact hfar A hA' (Finset.mem_filter.mpr ⟨hQ, hlt⟩)
      · exact hpal_sep A hA' B hB' hAB
    have hcard_le := hpal_max (insert Q palettes) hins_mem
    rw [Finset.card_insert_of_notMem hQ_notMem] at hcard_le; omega
  have hsub_jt : j * t - t = (j - 1) * t := by rw [Nat.sub_mul, one_mul]
  have hball_card : ∀ P ∈ palettes,
      (ball P).card ≤ ∑ d ∈ Finset.range s, t.choose d * ((j - 1) * t).choose d := fun P hP ↦ by
    have hball_eq : ball P =
        (Finset.range s).biUnion (fun d ↦ univSets.filter (fun Q ↦ (P \ Q).card = d)) := by
      ext Q; simp only [ball, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨hQu, hlt⟩ ↦ ⟨(P \ Q).card, hlt, hQu, rfl⟩,
        fun ⟨d, hd, hQu, hEq⟩ ↦ ⟨hQu, hEq ▸ hd⟩⟩
    rw [hball_eq]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [card_shell_eq_choose_mul_choose (hP_card P hP), hsub_jt]
  have hnat_bound :
      (j * t).choose t ≤
        palettes.card * ∑ d ∈ Finset.range s, t.choose d * ((j - 1) * t).choose d := by
    have hUcard : univSets.card = (j * t).choose t := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc (j * t).choose t = univSets.card := hUcard.symm
      _ ≤ (palettes.biUnion ball).card := Finset.card_le_card hcov
      _ ≤ ∑ P ∈ palettes, (ball P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ palettes, ∑ d ∈ Finset.range s, t.choose d * ((j - 1) * t).choose d :=
          Finset.sum_le_sum hball_card
      _ = palettes.card * ∑ d ∈ Finset.range s, t.choose d * ((j - 1) * t).choose d := by
          rw [Finset.sum_const, smul_eq_mul]
  let D : ℝ := ∑ d ∈ Finset.range s, (t.choose d : ℝ) * (((j - 1) * t).choose d : ℝ)
  have hD_pos : 0 < D := by
    have hge1 : (1 : ℝ) ≤ D := by
      dsimp only [D]
      calc (1 : ℝ) = (t.choose 0 : ℝ) * (((j - 1) * t).choose 0 : ℝ) := by simp
        _ ≤ ∑ d ∈ Finset.range s, (t.choose d : ℝ) * (((j - 1) * t).choose d : ℝ) :=
          Finset.single_le_sum
            (f := fun d ↦ (t.choose d : ℝ) * (((j - 1) * t).choose d : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hs1)
    linarith
  have hbound1 : ((j * t).choose t : ℝ) / D ≤ (palettes.card : ℝ) := by
    rw [div_le_iff₀ hD_pos]
    have hreal : ((j * t).choose t : ℝ) ≤ (palettes.card : ℝ) * D := by
      dsimp only [D]; exact_mod_cast hnat_bound
    linarith
  let R : ℝ := Real.exp 2 * (j : ℝ) * (Nat.ceil (Real.log H) : ℝ) ^ 2
  have hD_le : D ≤ (s : ℝ) * R ^ s := by
    calc D ≤ ∑ _d ∈ Finset.range s, R ^ s :=
          Finset.sum_le_sum fun d hd ↦
            choose_mul_choose_le_pow hH hj1 (Finset.mem_range.mp hd)
      _ = (s : ℝ) * R ^ s := by simp
  have hnum_ge : (j : ℝ) ^ t ≤ ((j * t).choose t : ℝ) := by exact_mod_cast pow_le_choose_mul hj1
  have hsR_pos : 0 < (s : ℝ) * R ^ s := by
    have : 0 < (s : ℝ) := Nat.cast_pos.mpr hs1
    have : 0 < R := by
      have : 0 < (j : ℝ) := Nat.cast_pos.mpr hj1
      have : 0 < (Nat.ceil (Real.log H) : ℝ) := Nat.cast_pos.mpr (one_le_ceil_log_of_two_le hH)
      positivity
    positivity
  have hbound2 : ((j : ℝ) ^ t) / ((s : ℝ) * R ^ s) ≤ (palettes.card : ℝ) :=
    ((div_le_div_of_nonneg_right hnum_ge hsR_pos.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD_pos hD_le)).trans hbound1
  exact ⟨palettes, hP_card, hbound1, hbound2, hpair⟩

/-- Asymptotic-threshold formulation of well-separated palette families
(`∃ H₀, ∀ H ≥ H₀, ∀ j, 1 ≤ j → j ≤ H → ...`). -/
theorem exists_well_separated_palettes :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ j : ℕ, 1 ≤ j → j ≤ H →
      let s := coverCoordParam H
      let t := paletteCardParam H
      ∃ palettes : Finset (Finset (Fin (j * t))),
        (∀ P ∈ palettes, P.card = t) ∧
        ((Nat.choose (j * t) t : ℝ) /
            (∑ d ∈ Finset.range s, (Nat.choose t d : ℝ) * (Nat.choose ((j - 1) * t) d : ℝ)) ≤
          (palettes.card : ℝ)) ∧
        (((j : ℝ) ^ t) /
            ((s : ℝ) * (Real.exp 2 * (j : ℝ) * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^ s) ≤
          (palettes.card : ℝ)) ∧
        ∀ P ∈ palettes, ∀ Q ∈ palettes, P ≠ Q →
          (P \ Q).card = (Q \ P).card ∧ s ≤ (P \ Q).card :=
  ⟨2, fun _ hH _ hj1 _ ↦ exists_well_separated_palettes_of_two_le hH hj1⟩

end WellSeparatedPalettes

/-! ### 4. Odd-Cycle Homomorphism Injectivity and Rotation Helpers -/

section CycleHelpers

private def stepFin {n : ℕ} : Fin (n + 2) → ℕ → Fin (n + 2)
  | x, 0 => x
  | x, m + 1 => stepFin (x + 1) m

private lemma val_stepFin {n : ℕ} :
    ∀ (x : Fin (n + 2)) (m : ℕ), (stepFin x m).val = (x.val + m) % (n + 2)
  | x, 0 => by simp [stepFin, Nat.mod_eq_of_lt x.isLt]
  | x, m + 1 => by
    rw [stepFin, val_stepFin (x + 1) m, Fin.val_add, Fin.val_one', Nat.mod_add_mod,
      Nat.mod_eq_of_lt (by omega : 1 < n + 2), add_assoc, add_comm 1 m]

private def homForwardWalk {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (ψ : SimpleGraph.cycleGraph (n + 2) →g G) :
    ∀ (x : Fin (n + 2)) (m : ℕ) (z : V), ψ (stepFin x m) = z → G.Walk (ψ x) z
  | _, 0, _, h => h ▸ SimpleGraph.Walk.nil
  | x, m + 1, z, h =>
    SimpleGraph.Walk.cons
      (ψ.map_adj (SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left x 1))))
      (homForwardWalk ψ (x + 1) m z h)

private lemma length_homForwardWalk {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (ψ : SimpleGraph.cycleGraph (n + 2) →g G) :
    ∀ (x : Fin (n + 2)) (m : ℕ) (z : V) (h : ψ (stepFin x m) = z),
      (homForwardWalk ψ x m z h).length = m
  | _, 0, _, h => by subst h; rfl
  | x, m + 1, z, h => by
    simp only [homForwardWalk, SimpleGraph.Walk.length_cons,
      length_homForwardWalk ψ (x + 1) m z h]

private lemma injective_of_hom_cycleGraph_of_le_eoddGirth {n : ℕ} (hodd : Odd (n + 2))
    {V : Type*} {G : SimpleGraph V} (hgirth : ((n + 2 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    (ψ : SimpleGraph.cycleGraph (n + 2) →g G) :
    Function.Injective ψ := by
  suffices hlt : ∀ a a' : Fin (n + 2), a.val < a'.val → ψ a ≠ ψ a' by
    intro a a' hEq
    rcases lt_trichotomy a.val a'.val with h1 | h2 | h3
    exacts [(hlt a a' h1 hEq).elim, Fin.ext h2, (hlt a' a h3 hEq.symm).elim]
  intro a a' haa' hEq
  let m₁ : ℕ := a'.val - a.val
  let m₂ : ℕ := (n + 2) - m₁
  have hsum : m₁ + m₂ = n + 2 := by omega
  have hstep₁ : stepFin a m₁ = a' := Fin.ext (by
    rw [val_stepFin, show a.val + m₁ = a'.val by omega, Nat.mod_eq_of_lt a'.isLt])
  have hstep₂ : stepFin a' m₂ = a := Fin.ext (by
    rw [val_stepFin, show a'.val + m₂ = (n + 2) + a.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt a.isLt])
  let w₁ := homForwardWalk ψ a m₁ (ψ a) ((congrArg ψ hstep₁).trans hEq.symm)
  let w₂ := homForwardWalk ψ a' m₂ (ψ a') ((congrArg ψ hstep₂).trans hEq)
  have hlen₁ : w₁.length = m₁ := length_homForwardWalk ψ a m₁ (ψ a) _
  have hlen₂ : w₂.length = m₂ := length_homForwardWalk ψ a' m₂ (ψ a') _
  have hodd_or : Odd m₁ ∨ Odd m₂ := by
    by_contra! hnot
    exact (Nat.not_even_iff_odd.mpr hodd) (hsum ▸ hnot.1.add hnot.2)
  rcases hodd_or with hodd₁ | hodd₂
  · have hle := hgirth.trans (hlen₁ ▸ w₁.eoddGirth_le_length_of_odd (hlen₁.symm ▸ hodd₁))
    have := ENat.natCast_le_natCast.mp hle; omega
  · have hle := hgirth.trans (hlen₂ ▸ w₂.eoddGirth_le_length_of_odd (hlen₂.symm ▸ hodd₂))
    have := ENat.natCast_le_natCast.mp hle; omega

private def rotateCycleCopy {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (v : SimpleGraph.Copy (SimpleGraph.cycleGraph (n + 2)) G) (k₀ : Fin (n + 2)) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph (n + 2)) G :=
  ⟨⟨fun x ↦ v (x + k₀), fun {x y} hxy ↦ by
      refine v.toHom.map_adj ?_
      rw [SimpleGraph.cycleGraph_adj] at hxy ⊢
      rwa [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]⟩,
    v.injective.comp (add_left_injective k₀)⟩

private lemma cycleGraph_adj_cast_succ {n m : ℕ} (hm : m + 1 < n + 2) :
    (SimpleGraph.cycleGraph (n + 2)).Adj ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ := by
  rw [SimpleGraph.cycleGraph_adj']
  refine Or.inr ?_
  rw [Fin.sub_val_of_le (Fin.le_def.mpr (Nat.le_succ m))]
  exact Nat.add_sub_cancel_left m 1

private lemma cycleGraph_adj_zero_one (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).Adj ⟨1, by omega⟩ 0 :=
  (cycleGraph_adj_cast_succ (n := n + 1) (m := 0) (by omega)).symm

private lemma cycleGraph_adj_last_zero (n : ℕ) :
    (SimpleGraph.cycleGraph (n + 3)).Adj (Fin.last (n + 2)) 0 :=
  SimpleGraph.cycleGraph_adj.mpr (Or.inr (by simp))

end CycleHelpers

/-! ### 5. Recursive Block-Palette Construction and Odd-Girth Amplification -/

section RecursiveAmplification

private lemma topEdgeLabeling_get_congr {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    {x₁ y₁ x₂ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    C.get x₁ y₁ h₁ = C.get x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private lemma topEdgeLabeling_get_swap_congr {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    {x₁ y₁ x₂ y₂ : V} (hx : x₁ = y₂) (hy : y₁ = x₂) (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂) :
    C.get x₁ y₁ h₁ = C.get x₂ y₂ h₂ := by
  subst hx; subst hy; exact C.get_comm y₁ x₁ h₁

private noncomputable def stagePalette {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ) :
    Finset (Finset (Fin ((j + 1) * paletteCardParam H))) :=
  (exists_well_separated_palettes_of_two_le hH2 (Nat.succ_pos j)).choose

private lemma stagePalette_card_mem {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ)
    {P : Finset (Fin ((j + 1) * paletteCardParam H))} (hP : P ∈ stagePalette hH2 j) :
    P.card = paletteCardParam H :=
  (exists_well_separated_palettes_of_two_le hH2 (Nat.succ_pos j)).choose_spec.1 P hP

private lemma stagePalette_card_ge {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ) :
    (((j + 1 : ℕ) : ℝ) ^ paletteCardParam H) /
      ((coverCoordParam H : ℝ) *
        (Real.exp 2 * ((j + 1 : ℕ) : ℝ) * (Nat.ceil (Real.log H) : ℝ) ^ 2) ^
          coverCoordParam H) ≤
      ((stagePalette hH2 j).card : ℝ) :=
  (exists_well_separated_palettes_of_two_le hH2 (Nat.succ_pos j)).choose_spec.2.2.1

private lemma stagePalette_sep {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ)
    {P Q : Finset (Fin ((j + 1) * paletteCardParam H))}
    (hP : P ∈ stagePalette hH2 j) (hQ : Q ∈ stagePalette hH2 j) (hPQ : P ≠ Q) :
    coverCoordParam H ≤ (P \ Q).card :=
  ((exists_well_separated_palettes_of_two_le hH2 (Nat.succ_pos j)).choose_spec.2.2.2
    P hP Q hQ hPQ).2

@[reducible] private def StageVert {H : ℕ} (hH2 : 2 ≤ H) : ℕ → Type
  | 0 => Unit
  | j + 1 => ↥(stagePalette hH2 j) × StageVert hH2 j

private noncomputable instance instFintypeStageVert {H : ℕ} (hH2 : 2 ≤ H) :
    ∀ j : ℕ, Fintype (StageVert hH2 j)
  | 0 => inferInstanceAs (Fintype Unit)
  | j + 1 =>
    let _ := instFintypeStageVert hH2 j
    inferInstanceAs (Fintype (↥(stagePalette hH2 j) × StageVert hH2 j))

private lemma card_stageVert {H : ℕ} (hH2 : 2 ≤ H) :
    ∀ j : ℕ, Fintype.card (StageVert hH2 j) = ∏ i ∈ Finset.range j, (stagePalette hH2 i).card
  | 0 => Fintype.card_unit
  | j + 1 => by
    rw [Fintype.card_congr (Equiv.refl (↥(stagePalette hH2 j) × StageVert hH2 j)),
      Fintype.card_prod, Fintype.card_coe, card_stageVert hH2 j, Finset.prod_range_succ, mul_comm]

private noncomputable def activeColorEquiv {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ)
    (P : ↥(stagePalette hH2 j)) :
    Fin (j * paletteCardParam H) ≃ ↥(Finset.univ \ P.1) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ P.1),
      Finset.card_univ, Fintype.card_fin, stagePalette_card_mem hH2 j P.2,
      Nat.add_mul, one_mul, Nat.add_sub_cancel])

private noncomputable def stageVertLabel {H : ℕ} (hH2 : 2 ≤ H) :
    ∀ (j : ℕ), Fin (j * paletteCardParam H) → StageVert hH2 j → Fin (j + 1)
  | 0, c, _ => Fin.elim0 (Fin.cast (Nat.zero_mul _) c)
  | j + 1, c, u =>
    if hc : c ∈ u.1.1 then Fin.last (j + 1)
    else Fin.castSucc (stageVertLabel hH2 j
      ((activeColorEquiv hH2 j u.1).symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩) u.2)

private lemma stageVertLabel_of_mem {H : ℕ} (hH2 : 2 ≤ H) {j : ℕ}
    {c : Fin ((j + 1) * paletteCardParam H)} {u : StageVert hH2 (j + 1)} (hc : c ∈ u.1.1) :
    stageVertLabel hH2 (j + 1) c u = Fin.last (j + 1) := by
  dsimp only [stageVertLabel]; split_ifs; rfl

private lemma stageVertLabel_of_notMem {H : ℕ} (hH2 : 2 ≤ H) {j : ℕ}
    {c : Fin ((j + 1) * paletteCardParam H)} {u : StageVert hH2 (j + 1)} (hc : c ∉ u.1.1) :
    stageVertLabel hH2 (j + 1) c u =
      Fin.castSucc (stageVertLabel hH2 j
        ((activeColorEquiv hH2 j u.1).symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩⟩)
        u.2) := by
  dsimp only [stageVertLabel]; split_ifs; rfl

private lemma stageVertLabel_activeColorEquiv {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ)
    (P : ↥(stagePalette hH2 j)) (d : Fin (j * paletteCardParam H)) (u₀ : StageVert hH2 j) :
    stageVertLabel hH2 (j + 1) (activeColorEquiv hH2 j P d).1 (P, u₀) =
      Fin.castSucc (stageVertLabel hH2 j d u₀) := by
  have hc : (activeColorEquiv hH2 j P d).1 ∉ P.1 :=
    (Finset.mem_sdiff.mp (activeColorEquiv hH2 j P d).2).2
  rw [stageVertLabel_of_notMem hH2 (u := (P, u₀)) hc]
  congr 2
  exact (activeColorEquiv hH2 j P).symm_apply_apply d

private lemma stageVertLabel_lt_of_notMem {H : ℕ} (hH2 : 2 ≤ H) {j : ℕ}
    {c : Fin ((j + 1) * paletteCardParam H)} {u : StageVert hH2 (j + 1)} (hc : c ∉ u.1.1) :
    (stageVertLabel hH2 (j + 1) c u).val < j + 1 := by
  rw [stageVertLabel_of_notMem hH2 hc, Fin.val_castSucc]
  exact (stageVertLabel hH2 j _ u.2).isLt

private lemma stageVertLabel_eq_last_iff {H : ℕ} (hH2 : 2 ≤ H) {j : ℕ}
    (c : Fin ((j + 1) * paletteCardParam H)) (u : StageVert hH2 (j + 1)) :
    stageVertLabel hH2 (j + 1) c u = Fin.last (j + 1) ↔ c ∈ u.1.1 := by
  by_cases hc : c ∈ u.1.1
  · exact ⟨fun _ ↦ hc, fun _ ↦ stageVertLabel_of_mem hH2 hc⟩
  · refine ⟨fun hEq ↦ ?_, fun hmem ↦ (hc hmem).elim⟩
    have hlt := stageVertLabel_lt_of_notMem hH2 hc
    rw [hEq, Fin.val_last] at hlt; omega

private noncomputable def paletteOrderEquiv {H : ℕ} (hH2 : 2 ≤ H) (j : ℕ) :
    ↥(stagePalette hH2 j) ≃ Fin (stagePalette hH2 j).card := by
  classical
  exact (Fintype.equivFin ↥(stagePalette hH2 j)).trans (finCongr (Fintype.card_coe _))

private noncomputable def diffColorEmb {H : ℕ} (hH2 : 2 ≤ H) {j : ℕ}
    (A B : ↥(stagePalette hH2 j)) (hAB : A ≠ B) :
    Fin (coverCoordParam H) ↪ ↥(A.1 \ B.1) :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact stagePalette_sep hH2 j A.2 B.2 (Subtype.coe_ne_coe.mpr hAB))).some

private noncomputable def crossTuple {H : ℕ} (hH2 : 2 ≤ H) {j : ℕ} (hj : j + 1 ≤ H)
    (P : ↥(stagePalette hH2 j))
    (col : Fin (coverCoordParam H) → Fin ((j + 1) * paletteCardParam H))
    (hact : ∀ d, col d ∉ P.1) (u₀ : StageVert hH2 j) :
    Fin (coverCoordParam H) → Fin H :=
  fun d ↦ ⟨(stageVertLabel hH2 (j + 1) (col d) (P, u₀)).val,
    (stageVertLabel_lt_of_notMem hH2 (u := (P, u₀)) (hact d)).trans_le hj⟩

section FixedCoveringAndBase

variable {H q : ℕ} (hH2 : 2 ≤ H)
  (τ : SimpleGraph.TopEdgeLabeling (Fin (H + 1)) (Fin q))
  (f g : (Fin (coverCoordParam H) → Fin H) → (Fin (coverCoordParam H) → Fin H))
  (hf_cov : ∀ x y, ∃ d, x d = f y d ∨ y d = g x d)

private noncomputable def crossPrimaryOrdered {j : ℕ} (hj : j + 1 ≤ H)
    (P Q : ↥(stagePalette hH2 j)) (hPQ : P ≠ Q)
    (u₀ v₀ : StageVert hH2 j) : Fin ((j + 1) * paletteCardParam H) := by
  classical
  let aCol := fun d ↦ (diffColorEmb hH2 Q P hPQ.symm d).1
  let bCol := fun d ↦ (diffColorEmb hH2 P Q hPQ d).1
  have ha_act : ∀ d, aCol d ∉ P.1 := fun d ↦
    (Finset.mem_sdiff.mp (diffColorEmb hH2 Q P hPQ.symm d).2).2
  have hb_act : ∀ d, bCol d ∉ Q.1 := fun d ↦
    (Finset.mem_sdiff.mp (diffColorEmb hH2 P Q hPQ d).2).2
  let x := crossTuple hH2 hj P aCol ha_act u₀
  let y := crossTuple hH2 hj Q bCol hb_act v₀
  exact if hx : ∃ d, x d = f y d then aCol hx.choose
    else
      have hy : ∃ d, y d = g x d := by
        obtain ⟨d, hd⟩ := hf_cov x y
        exact ⟨d, hd.resolve_left fun hxd ↦ hx ⟨d, hxd⟩⟩
      bCol hy.choose

private lemma crossPrimaryOrdered_mem_sdiff_union {j : ℕ} (hj : j + 1 ≤ H)
    (P Q : ↥(stagePalette hH2 j)) (hPQ : P ≠ Q) (u₀ v₀ : StageVert hH2 j) :
    let c := crossPrimaryOrdered hH2 f g hf_cov hj P Q hPQ u₀ v₀
    c ∈ Q.1 \ P.1 ∨ c ∈ P.1 \ Q.1 := by
  classical
  dsimp only [crossPrimaryOrdered]
  split_ifs with hx
  · exact Or.inl (diffColorEmb hH2 Q P hPQ.symm hx.choose).2
  · exact Or.inr (diffColorEmb hH2 P Q hPQ _).2

private lemma crossPrimaryOrdered_unique_label_left {j : ℕ} (hj : j + 1 ≤ H)
    {P Q : ↥(stagePalette hH2 j)} (hPQ : P ≠ Q)
    {c : Fin ((j + 1) * paletteCardParam H)} (hcQ : c ∈ Q.1) {u₀ u₀' v₀ : StageVert hH2 j}
    (hu : crossPrimaryOrdered hH2 f g hf_cov hj P Q hPQ u₀ v₀ = c)
    (hu' : crossPrimaryOrdered hH2 f g hf_cov hj P Q hPQ u₀' v₀ = c) :
    stageVertLabel hH2 (j + 1) c (P, u₀) = stageVertLabel hH2 (j + 1) c (P, u₀') := by
  classical
  let aCol := fun d ↦ (diffColorEmb hH2 Q P hPQ.symm d).1
  let bCol := fun d ↦ (diffColorEmb hH2 P Q hPQ d).1
  have ha_inj : Function.Injective aCol :=
    Subtype.val_injective.comp (diffColorEmb hH2 Q P hPQ.symm).injective
  have ha_act : ∀ d, aCol d ∉ P.1 := fun d ↦
    (Finset.mem_sdiff.mp (diffColorEmb hH2 Q P hPQ.symm d).2).2
  have hb_act : ∀ d, bCol d ∉ Q.1 := fun d ↦
    (Finset.mem_sdiff.mp (diffColorEmb hH2 P Q hPQ d).2).2
  let y := crossTuple hH2 hj Q bCol hb_act v₀
  have hextract : ∀ w₀ : StageVert hH2 j,
      crossPrimaryOrdered hH2 f g hf_cov hj P Q hPQ w₀ v₀ = c →
        ∃ d₀ : Fin (coverCoordParam H), aCol d₀ = c ∧
          (stageVertLabel hH2 (j + 1) c (P, w₀)).val = (f y d₀).val := fun w₀ hw ↦ by
    dsimp only [crossPrimaryOrdered] at hw
    split_ifs at hw with hx
    · refine ⟨hx.choose, hw, ?_⟩
      have hspec := congrArg Fin.val hx.choose_spec
      dsimp only [crossTuple] at hspec; rw [← hw]; exact hspec
    · exfalso
      let xw := crossTuple hH2 hj P aCol ha_act w₀
      have hy : ∃ d, y d = g xw d := by
        obtain ⟨d, hd⟩ := hf_cov xw y
        exact ⟨d, hd.resolve_left fun hxd ↦ hx ⟨d, hxd⟩⟩
      have hb_mem : (diffColorEmb hH2 P Q hPQ hy.choose).1 ∈ P.1 \ Q.1 :=
        (diffColorEmb hH2 P Q hPQ hy.choose).2
      rw [hw] at hb_mem
      exact (Finset.mem_sdiff.mp hb_mem).2 hcQ
  obtain ⟨d₀, hd₀c, hval₁⟩ := hextract u₀ hu
  obtain ⟨d₀', hd₀'c, hval₂⟩ := hextract u₀' hu'
  obtain rfl : d₀ = d₀' := ha_inj (hd₀c.trans hd₀'c.symm)
  exact Fin.ext (hval₁.trans hval₂.symm)

private lemma crossPrimaryOrdered_unique_label_right {j : ℕ} (hj : j + 1 ≤ H)
    {Q P : ↥(stagePalette hH2 j)} (hQP : Q ≠ P)
    {c : Fin ((j + 1) * paletteCardParam H)} (hcP : c ∉ P.1) {v₀ u₀ u₀' : StageVert hH2 j}
    (hu : crossPrimaryOrdered hH2 f g hf_cov hj Q P hQP v₀ u₀ = c)
    (hu' : crossPrimaryOrdered hH2 f g hf_cov hj Q P hQP v₀ u₀' = c) :
    stageVertLabel hH2 (j + 1) c (P, u₀) = stageVertLabel hH2 (j + 1) c (P, u₀') := by
  classical
  let aCol := fun d ↦ (diffColorEmb hH2 P Q hQP.symm d).1
  let bCol := fun d ↦ (diffColorEmb hH2 Q P hQP d).1
  have hb_inj : Function.Injective bCol :=
    Subtype.val_injective.comp (diffColorEmb hH2 Q P hQP).injective
  have ha_act : ∀ d, aCol d ∉ Q.1 := fun d ↦
    (Finset.mem_sdiff.mp (diffColorEmb hH2 P Q hQP.symm d).2).2
  have hb_act : ∀ d, bCol d ∉ P.1 := fun d ↦
    (Finset.mem_sdiff.mp (diffColorEmb hH2 Q P hQP d).2).2
  let x := crossTuple hH2 hj Q aCol ha_act v₀
  have hextract : ∀ w₀ : StageVert hH2 j,
      crossPrimaryOrdered hH2 f g hf_cov hj Q P hQP v₀ w₀ = c →
        ∃ d₀ : Fin (coverCoordParam H), bCol d₀ = c ∧
          (stageVertLabel hH2 (j + 1) c (P, w₀)).val = (g x d₀).val := fun w₀ hw ↦ by
    dsimp only [crossPrimaryOrdered] at hw
    split_ifs at hw with hx
    · exfalso
      have ha_mem : (diffColorEmb hH2 P Q hQP.symm hx.choose).1 ∈ P.1 \ Q.1 :=
        (diffColorEmb hH2 P Q hQP.symm hx.choose).2
      rw [hw] at ha_mem
      exact hcP (Finset.mem_sdiff.mp ha_mem).1
    · have hy : ∃ d, crossTuple hH2 hj P bCol hb_act w₀ d = g x d := by
        obtain ⟨d, hd⟩ := hf_cov x (crossTuple hH2 hj P bCol hb_act w₀)
        exact ⟨d, hd.resolve_left fun hxd ↦ hx ⟨d, hxd⟩⟩
      refine ⟨hy.choose, hw, ?_⟩
      have hspec := congrArg Fin.val hy.choose_spec
      dsimp only [crossTuple] at hspec; rw [← hw]; exact hspec
  obtain ⟨d₀, hd₀c, hval₁⟩ := hextract u₀ hu
  obtain ⟨d₀', hd₀'c, hval₂⟩ := hextract u₀' hu'
  obtain rfl : d₀ = d₀' := hb_inj (hd₀c.trans hd₀'c.symm)
  exact Fin.ext (hval₁.trans hval₂.symm)

private noncomputable def crossPrimarySymm {j : ℕ} (hj : j + 1 ≤ H)
    (u v : StageVert hH2 (j + 1)) (hPQ : u.1 ≠ v.1) :
    Fin ((j + 1) * paletteCardParam H) :=
  if (paletteOrderEquiv hH2 j u.1).val < (paletteOrderEquiv hH2 j v.1).val then
    crossPrimaryOrdered hH2 f g hf_cov hj u.1 v.1 hPQ u.2 v.2
  else
    crossPrimaryOrdered hH2 f g hf_cov hj v.1 u.1 hPQ.symm v.2 u.2

private lemma crossPrimarySymm_comm {j : ℕ} (hj : j + 1 ≤ H)
    (u v : StageVert hH2 (j + 1)) (hPQ : u.1 ≠ v.1) :
    crossPrimarySymm hH2 f g hf_cov hj v u hPQ.symm =
      crossPrimarySymm hH2 f g hf_cov hj u v hPQ := by
  have hne_ord : (paletteOrderEquiv hH2 j u.1).val ≠ (paletteOrderEquiv hH2 j v.1).val := fun h ↦
    hPQ ((paletteOrderEquiv hH2 j).injective (Fin.ext h))
  dsimp only [crossPrimarySymm]
  split_ifs with h1 h2
  exacts [by omega, rfl, rfl, by omega]

private lemma crossPrimarySymm_mem_sdiff_union {j : ℕ} (hj : j + 1 ≤ H)
    (u v : StageVert hH2 (j + 1)) (hPQ : u.1 ≠ v.1) :
    let c := crossPrimarySymm hH2 f g hf_cov hj u v hPQ
    c ∈ v.1.1 \ u.1.1 ∨ c ∈ u.1.1 \ v.1.1 := by
  dsimp only [crossPrimarySymm]
  split_ifs
  · exact crossPrimaryOrdered_mem_sdiff_union hH2 f g hf_cov hj u.1 v.1 hPQ u.2 v.2
  · exact (crossPrimaryOrdered_mem_sdiff_union hH2 f g hf_cov hj v.1 u.1 hPQ.symm v.2 u.2).symm

private lemma crossPrimarySymm_labels_ne {j : ℕ} (hj : j + 1 ≤ H)
    (u v : StageVert hH2 (j + 1)) (hPQ : u.1 ≠ v.1) :
    let c := crossPrimarySymm hH2 f g hf_cov hj u v hPQ
    stageVertLabel hH2 (j + 1) c u ≠ stageVertLabel hH2 (j + 1) c v := by
  intro c hEq
  rcases crossPrimarySymm_mem_sdiff_union hH2 f g hf_cov hj u v hPQ with hvu | huv
  · obtain ⟨hcv, hcu⟩ := Finset.mem_sdiff.mp hvu
    have hlt := stageVertLabel_lt_of_notMem hH2 (u := u) hcu
    rw [hEq, stageVertLabel_of_mem hH2 (u := v) hcv, Fin.val_last] at hlt; omega
  · obtain ⟨hcu, hcv⟩ := Finset.mem_sdiff.mp huv
    have hlt := stageVertLabel_lt_of_notMem hH2 (u := v) hcv
    rw [← hEq, stageVertLabel_of_mem hH2 (u := u) hcu, Fin.val_last] at hlt; omega

private noncomputable def stageEdgeLabeling :
    ∀ (j : ℕ), j ≤ H →
      SimpleGraph.TopEdgeLabeling (StageVert hH2 j) (Fin (j * paletteCardParam H) × Fin q)
  | 0, _ =>
    SimpleGraph.EdgeLabeling.mk
      (fun u v huv ↦ (huv (Subsingleton.elim u v)).elim)
      (fun u v huv ↦ (huv (Subsingleton.elim u v)).elim)
  | j + 1, hj =>
    let κprev := stageEdgeLabeling j (Nat.le_of_succ_le hj)
    SimpleGraph.EdgeLabeling.mk
      (fun u v huv ↦
        if hPQ : u.1 = v.1 then
          have hu₂v₂ : u.2 ≠ v.2 := fun h2 ↦ huv (Prod.ext hPQ h2)
          let db := κprev.get u.2 v.2 hu₂v₂
          ((activeColorEquiv hH2 j u.1 db.1).1, db.2)
        else
          let c := crossPrimarySymm hH2 f g hf_cov hj u v hPQ
          let zu := Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 (j + 1) c u)
          let zv := Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 (j + 1) c v)
          have hz_ne : zu ≠ zv := (Fin.castLE_injective (Nat.add_le_add_right hj 1)).ne
            (crossPrimarySymm_labels_ne hH2 f g hf_cov hj u v hPQ)
          (c, τ.get zu zv hz_ne))
      (fun u v huv ↦ by
        rcases u with ⟨P, u₀⟩; rcases v with ⟨Q, v₀⟩
        by_cases hPQ : P = Q
        · subst hPQ
          have hu₀v₀ : u₀ ≠ v₀ := fun h2 ↦ huv (Prod.ext rfl h2)
          simp only [↓reduceDIte]
          rw [κprev.get_comm u₀ v₀ hu₀v₀.symm]
        · have hQP : Q ≠ P := fun h ↦ hPQ h.symm
          simp only [hPQ, hQP, ↓reduceDIte]
          have hc_eq := crossPrimarySymm_comm hH2 f g hf_cov hj (P, u₀) (Q, v₀) hPQ
          exact Prod.ext hc_eq (topEdgeLabeling_get_swap_congr τ
            (congrArg (fun c' ↦ Fin.castLE _ (stageVertLabel hH2 (j + 1) c' (Q, v₀))) hc_eq)
            (congrArg (fun c' ↦ Fin.castLE _ (stageVertLabel hH2 (j + 1) c' (P, u₀))) hc_eq) _ _))

private lemma stageEdgeLabeling_get_same_block {j : ℕ} (hj : j + 1 ≤ H)
    (P : ↥(stagePalette hH2 j)) {u₀ v₀ : StageVert hH2 j} (hu₀v₀ : u₀ ≠ v₀)
    (hne : ((P, u₀) : StageVert hH2 (j + 1)) ≠ (P, v₀)) :
    let db := (stageEdgeLabeling hH2 τ f g hf_cov j (Nat.le_of_succ_le hj)).get u₀ v₀ hu₀v₀
    (stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).get (P, u₀) (P, v₀) hne =
      ((activeColorEquiv hH2 j P db.1).1, db.2) := by
  intro db
  rw [stageEdgeLabeling, SimpleGraph.EdgeLabeling.get_mk]
  simp only [↓reduceDIte]; rfl

private lemma stageEdgeLabeling_get_diff_block {j : ℕ} (hj : j + 1 ≤ H)
    {u v : StageVert hH2 (j + 1)} (hPQ : u.1 ≠ v.1) (hne : u ≠ v) :
    let c := crossPrimarySymm hH2 f g hf_cov hj u v hPQ
    let zu := Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 (j + 1) c u)
    let zv := Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 (j + 1) c v)
    have hz_ne : zu ≠ zv := (Fin.castLE_injective (Nat.add_le_add_right hj 1)).ne
      (crossPrimarySymm_labels_ne hH2 f g hf_cov hj u v hPQ)
    (stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).get u v hne = (c, τ.get zu zv hz_ne) := by
  intro c zu zv hz_ne
  rw [stageEdgeLabeling, SimpleGraph.EdgeLabeling.get_mk]
  simp only [hPQ, ↓reduceDIte]; rfl

/-- Invariant (i): every monochromatic subgraph of `stageEdgeLabeling` lifts `τ.labelGraph b`
along `stageVertLabel`. -/
private lemma stage_invariant_compatibility :
    ∀ (j : ℕ) (hj : j ≤ H) {u v : StageVert hH2 j} (huv : u ≠ v)
      {c : Fin (j * paletteCardParam H)} {b : Fin q},
      (stageEdgeLabeling hH2 τ f g hf_cov j hj).get u v huv = (c, b) →
        (τ.labelGraph b).Adj
          (Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 j c u))
          (Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 j c v))
  | 0, _, u, v, huv, _, _, _ => (huv (Subsingleton.elim u v)).elim
  | j + 1, hj, u, v, huv, c, b, hget => by
    rcases u with ⟨P, u₀⟩; rcases v with ⟨Q, v₀⟩
    by_cases hPQ : P = Q
    · subst hPQ
      have hu₀v₀ : u₀ ≠ v₀ := fun h2 ↦ huv (Prod.ext rfl h2)
      rw [stageEdgeLabeling_get_same_block hH2 τ f g hf_cov hj P hu₀v₀ huv] at hget
      obtain ⟨hc_eq, hb_eq⟩ := Prod.mk.inj hget
      let db := (stageEdgeLabeling hH2 τ f g hf_cov j (Nat.le_of_succ_le hj)).get u₀ v₀ hu₀v₀
      have ih := stage_invariant_compatibility j (Nat.le_of_succ_le hj) hu₀v₀
        (Prod.ext rfl hb_eq : db = (db.1, b))
      subst hc_eq
      rwa [stageVertLabel_activeColorEquiv, stageVertLabel_activeColorEquiv]
    · rw [stageEdgeLabeling_get_diff_block hH2 τ f g hf_cov hj (u := (P, u₀)) (v := (Q, v₀))
        hPQ huv] at hget
      obtain ⟨hc_eq, hb_eq⟩ := Prod.mk.inj hget
      subst hc_eq
      exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨(Fin.castLE_injective _).ne
        (crossPrimarySymm_labels_ne hH2 f g hf_cov hj (P, u₀) (Q, v₀) hPQ), hb_eq⟩

private noncomputable def stageLabelHom {j : ℕ} (hj : j ≤ H)
    (c : Fin (j * paletteCardParam H)) (b : Fin q) :
    ((stageEdgeLabeling hH2 τ f g hf_cov j hj).labelGraph (c, b)) →g τ.labelGraph b :=
  ⟨fun u ↦ Fin.castLE (Nat.add_le_add_right hj 1) (stageVertLabel hH2 j c u),
    fun {u v} hadj ↦ by
      obtain ⟨huv, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
      exact stage_invariant_compatibility hH2 τ f g hf_cov j hj huv hget⟩

/-- Invariant (iii), part 1: active-to-active edges of primary color `c` stay in a single block. -/
private lemma stage_same_block_of_active_adj {j : ℕ} (hj : j + 1 ≤ H)
    {c : Fin ((j + 1) * paletteCardParam H)} {b : Fin q}
    {u v : StageVert hH2 (j + 1)} (hcu : c ∉ u.1.1) (hcv : c ∉ v.1.1)
    (hadj : ((stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).labelGraph (c, b)).Adj u v) :
    u.1 = v.1 := by
  by_contra hPQ
  obtain ⟨hne, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
  rw [stageEdgeLabeling_get_diff_block hH2 τ f g hf_cov hj hPQ hne] at hget
  have hc_eq : crossPrimarySymm hH2 f g hf_cov hj u v hPQ = c := (Prod.mk.inj hget).1
  rcases crossPrimarySymm_mem_sdiff_union hH2 f g hf_cov hj u v hPQ with hvu | huv
  · rw [hc_eq] at hvu; exact hcv (Finset.mem_sdiff.mp hvu).1
  · rw [hc_eq] at huv; exact hcu (Finset.mem_sdiff.mp huv).1

/-- Invariant (iii), part 2: edges of primary color `c ∈ Q \ P` to a fixed `v ∈ V_Q` assign a
unique `stageVertLabel` on `V_P`. -/
private lemma stage_unique_label_of_active_missing_adj {j : ℕ} (hj : j + 1 ≤ H)
    {P Q : ↥(stagePalette hH2 j)} {c : Fin ((j + 1) * paletteCardParam H)} {b : Fin q}
    (hcP : c ∉ P.1) (hcQ : c ∈ Q.1) {u₀ u₀' v₀ : StageVert hH2 j}
    (hadj₁ : ((stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).labelGraph (c, b)).Adj
      (P, u₀) (Q, v₀))
    (hadj₂ : ((stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).labelGraph (c, b)).Adj
      (P, u₀') (Q, v₀)) :
    stageVertLabel hH2 (j + 1) c (P, u₀) = stageVertLabel hH2 (j + 1) c (P, u₀') := by
  have hPQ : P ≠ Q := fun hEq ↦ hcP (hEq ▸ hcQ)
  obtain ⟨hne₁, hget₁⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (P, u₀) (Q, v₀)).mp hadj₁
  obtain ⟨hne₂, hget₂⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (P, u₀') (Q, v₀)).mp hadj₂
  rw [stageEdgeLabeling_get_diff_block hH2 τ f g hf_cov hj (u := (P, u₀)) (v := (Q, v₀))
    hPQ hne₁] at hget₁
  rw [stageEdgeLabeling_get_diff_block hH2 τ f g hf_cov hj (u := (P, u₀')) (v := (Q, v₀))
    hPQ hne₂] at hget₂
  have hc₁ : crossPrimarySymm hH2 f g hf_cov hj (P, u₀) (Q, v₀) hPQ = c := (Prod.mk.inj hget₁).1
  have hc₂ : crossPrimarySymm hH2 f g hf_cov hj (P, u₀') (Q, v₀) hPQ = c := (Prod.mk.inj hget₂).1
  dsimp only [crossPrimarySymm] at hc₁ hc₂
  split_ifs at hc₁ hc₂
  · exact crossPrimaryOrdered_unique_label_left hH2 f g hf_cov hj hPQ hcQ hc₁ hc₂
  · exact crossPrimaryOrdered_unique_label_right hH2 f g hf_cov hj hPQ.symm hcP hc₁ hc₂

/-- Invariant (iv): at every stage `0 ≤ j ≤ H`, every color class of `stageEdgeLabeling` is
$\mathcal{O}_{r+1}$-free whenever every color class of `τ` is $\mathcal{O}_r$-free. -/
private lemma stage_invariant_odd_cycle_free {r : ℕ}
    (hτ : ∀ b : Fin q, IsOddCycleFamilyFree r (τ.labelGraph b)) :
    ∀ (j : ℕ) (hj : j ≤ H) (cb : Fin (j * paletteCardParam H) × Fin q),
      IsOddCycleFamilyFree (r + 1) ((stageEdgeLabeling hH2 τ f g hf_cov j hj).labelGraph cb)
  | 0, _, _ => isOddCycleFamilyFree_of_card_le_two (r + 1) (by simp [StageVert]) _
  | j + 1, hj, ⟨c, b⟩ => by
    rw [isOddCycleFamilyFree_def]
    intro i hi1 hir1 ⟨v⟩
    let hom := stageLabelHom hH2 τ f g hf_cov hj c b
    by_cases hir : i ≤ r
    · exact ((hτ b).of_hom (hom.comp v.toHom)) i hi1 hir (SimpleGraph.IsContained.refl _)
    · obtain rfl : i = r + 1 := by omega
      have hlen : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
      rw [hlen] at v
      let ψ : SimpleGraph.cycleGraph ((2 * r + 1) + 2) →g τ.labelGraph b := hom.comp v.toHom
      have hgirth : ((((2 * r + 1) + 2 : ℕ) : ℕ∞)) ≤ (τ.labelGraph b).eoddGirth := by
        have hg := isOddCycleFamilyFree_iff_le_eoddGirth.mp (hτ b)
        rwa [show (2 * r + 1) + 2 = 2 * r + 3 by ring]
      have hψ_inj : Function.Injective ψ :=
        injective_of_hom_cycleGraph_of_le_eoddGirth ⟨r + 1, by ring⟩ hgirth ψ
      have hL_inj : Function.Injective (fun x : Fin ((2 * r + 1) + 2) ↦
          stageVertLabel hH2 (j + 1) c (v x)) :=
        fun _ _ hEq ↦ hψ_inj (congrArg (Fin.castLE (Nat.add_le_add_right hj 1)) hEq)
      by_cases hlast : ∃ k₀ : Fin ((2 * r + 1) + 2),
          stageVertLabel hH2 (j + 1) c (v k₀) = Fin.last (j + 1)
      · obtain ⟨k₀, hk₀⟩ := hlast
        let vRot := rotateCycleCopy v k₀
        have hRot_inj : Function.Injective (fun x : Fin ((2 * r + 1) + 2) ↦
            stageVertLabel hH2 (j + 1) c (vRot x)) := hL_inj.comp (add_left_injective k₀)
        have hRot0 : stageVertLabel hH2 (j + 1) c (vRot 0) = Fin.last (j + 1) := by
          change stageVertLabel hH2 (j + 1) c (v (0 + k₀)) = Fin.last (j + 1); rwa [zero_add]
        have hc_mem0 : c ∈ (vRot 0).1.1 := (stageVertLabel_eq_last_iff hH2 c (vRot 0)).mp hRot0
        have hc_act : ∀ x : Fin ((2 * r + 1) + 2), x ≠ 0 → c ∉ (vRot x).1.1 :=
          fun x hx0 hmem ↦ hx0 (hRot_inj
            (((stageVertLabel_eq_last_iff hH2 c (vRot x)).mpr hmem).trans hRot0.symm))
        have hpath_block : ∀ m : ℕ, (hm : m + 1 < (2 * r + 1) + 2) →
            (vRot ⟨m + 1, hm⟩).1 = (vRot ⟨1, by omega⟩).1 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            have hm' : m + 1 < (2 * r + 1) + 2 := Nat.lt_of_succ_lt hm
            have hadj := vRot.toHom.map_adj (cycleGraph_adj_cast_succ hm)
            exact (stage_same_block_of_active_adj hH2 τ f g hf_cov hj
              (hc_act ⟨m + 1, hm'⟩ (Fin.ne_of_val_ne (by simp)))
              (hc_act ⟨m + 2, hm⟩ (Fin.ne_of_val_ne (by simp))) hadj).symm.trans (ih hm')
        let P := (vRot ⟨1, by omega⟩).1
        let Q := (vRot 0).1
        have hcP : c ∉ P.1 := hc_act ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp))
        have hlast_block : (vRot (Fin.last (2 * r + 2))).1 = P :=
          hpath_block (2 * r + 1) (by omega)
        rcases h1 : vRot ⟨1, by omega⟩ with ⟨P₁, u₁⟩
        rcases h2 : vRot (Fin.last (2 * r + 2)) with ⟨P₂, u₂⟩
        rcases h0 : vRot 0 with ⟨Q₀, w₀⟩
        obtain rfl : P₁ = P := congrArg Prod.fst h1.symm
        obtain rfl : P₂ = P := (congrArg Prod.fst h2.symm).trans hlast_block
        obtain rfl : Q₀ = Q := congrArg Prod.fst h0.symm
        have hadj₁ : ((stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).labelGraph (c, b)).Adj
            (P, u₁) (Q, w₀) := h1 ▸ h0 ▸ vRot.toHom.map_adj (cycleGraph_adj_zero_one (2 * r))
        have hadj₂ : ((stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).labelGraph (c, b)).Adj
            (P, u₂) (Q, w₀) := h2 ▸ h0 ▸ vRot.toHom.map_adj (cycleGraph_adj_last_zero (2 * r))
        have hL_eq : stageVertLabel hH2 (j + 1) c (vRot ⟨1, by omega⟩) =
            stageVertLabel hH2 (j + 1) c (vRot (Fin.last (2 * r + 2))) := by
          rw [h1, h2]
          exact stage_unique_label_of_active_missing_adj hH2 τ f g hf_cov hj hcP hc_mem0
            hadj₁ hadj₂
        have hval_eq : (1 : ℕ) = 2 * r + 2 := congrArg Fin.val (hRot_inj hL_eq)
        omega
      · push Not at hlast
        have hc_act : ∀ x : Fin ((2 * r + 1) + 2), c ∉ (v x).1.1 := fun x hmem ↦
          hlast x ((stageVertLabel_eq_last_iff hH2 c (v x)).mpr hmem)
        have hall_same : ∀ m : ℕ, (hm : m < (2 * r + 1) + 2) → (v ⟨m, hm⟩).1 = (v 0).1 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            have hm' : m < (2 * r + 1) + 2 := Nat.lt_of_succ_lt hm
            have hadj := v.toHom.map_adj (cycleGraph_adj_cast_succ hm)
            exact (stage_same_block_of_active_adj hH2 τ f g hf_cov hj
              (hc_act ⟨m, hm'⟩) (hc_act ⟨m + 1, hm⟩) hadj).symm.trans (ih hm')
        let P := (v 0).1
        have hP_all : ∀ k : Fin ((2 * r + 1) + 2), (v k).1 = P := fun k ↦ hall_same k.val k.isLt
        have hcP : c ∉ P.1 := hc_act 0
        let d : Fin (j * paletteCardParam H) :=
          (activeColorEquiv hH2 j P).symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcP⟩⟩
        have hφd : (activeColorEquiv hH2 j P d).1 = c :=
          congrArg Subtype.val ((activeColorEquiv hH2 j P).apply_symm_apply _)
        let vPrev : SimpleGraph.Copy (SimpleGraph.cycleGraph ((2 * r + 1) + 2))
            ((stageEdgeLabeling hH2 τ f g hf_cov j (Nat.le_of_succ_le hj)).labelGraph (d, b)) :=
          ⟨⟨fun k ↦ (v k).2, fun {k₁ k₂} hk₁₂ ↦ by
              obtain ⟨hne, hget⟩ :=
                (SimpleGraph.TopEdgeLabeling.labelGraph_adj _ _).mp (v.toHom.map_adj hk₁₂)
              have hk₁ : v k₁ = (P, (v k₁).2) := Prod.ext (hP_all k₁) rfl
              have hk₂ : v k₂ = (P, (v k₂).2) := Prod.ext (hP_all k₂) rfl
              have hne₂ : (v k₁).2 ≠ (v k₂).2 := fun hEq₂ ↦
                hne (hk₁.trans ((congrArg (Prod.mk P) hEq₂).trans hk₂.symm))
              have hne_pair : ((P, (v k₁).2) : StageVert hH2 (j + 1)) ≠ (P, (v k₂).2) :=
                fun h ↦ hne₂ (Prod.mk.inj h).2
              have hget' :
                  (stageEdgeLabeling hH2 τ f g hf_cov (j + 1) hj).get
                    (P, (v k₁).2) (P, (v k₂).2) hne_pair = (c, b) :=
                (topEdgeLabeling_get_congr _ hk₁.symm hk₂.symm hne_pair hne).trans hget
              rw [stageEdgeLabeling_get_same_block hH2 τ f g hf_cov hj P hne₂ hne_pair] at hget'
              obtain ⟨hc_eq, hb_eq⟩ := Prod.mk.inj hget'
              have hd_eq :
                  ((stageEdgeLabeling hH2 τ f g hf_cov j (Nat.le_of_succ_le hj)).get
                    (v k₁).2 (v k₂).2 hne₂).1 = d :=
                (activeColorEquiv hH2 j P).injective (Subtype.ext (hc_eq.trans hφd.symm))
              exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj _ _).mpr
                ⟨hne₂, Prod.ext hd_eq hb_eq⟩⟩,
            fun k₁ k₂ hEq₂ ↦ v.injective (Prod.ext ((hP_all k₁).trans (hP_all k₂).symm) hEq₂)⟩
        have hcont : SimpleGraph.cycleGraph (2 * (r + 1) + 1) ⊑
            (stageEdgeLabeling hH2 τ f g hf_cov j (Nat.le_of_succ_le hj)).labelGraph (d, b) :=
          hlen.symm ▸ ⟨vPrev⟩
        exact stage_invariant_odd_cycle_free hτ j (Nat.le_of_succ_le hj) (d, b)
          (r + 1) (by omega) le_rfl hcont

end FixedCoveringAndBase

private lemma amplificationOrder_le_card_stageVert {H : ℕ} (hH : 3 ≤ H) :
    have hH2 : 2 ≤ H := by omega
    amplificationOrder H ≤ Fintype.card (StageVert hH2 H) := by
  intro hH2
  rw [amplificationOrder_def, card_stageVert hH2 H]
  apply Nat.ceil_le.mpr
  let s := coverCoordParam H
  let t := paletteCardParam H
  let L := Nat.ceil (Real.log H)
  have hst : s ≤ t := (coverCoordParam_lt_paletteCardParam hH).le
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (one_le_coverCoordParam H)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (one_le_ceil_log_of_two_le hH2)
  let D₀ : ℝ := (s : ℝ) * (Real.exp 2 * (L : ℝ) ^ 2) ^ s
  have hD₀_pos : 0 < D₀ := by positivity
  have hterm : ∀ i ∈ Finset.range H,
      (((i + 1 : ℕ) : ℝ) ^ (t - s)) / D₀ ≤ ((stagePalette hH2 i).card : ℝ) := fun i _ ↦ by
    have hpow_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ s := pow_pos (by positivity) s
    have hnum_split : ((i + 1 : ℕ) : ℝ) ^ t =
        ((i + 1 : ℕ) : ℝ) ^ (t - s) * ((i + 1 : ℕ) : ℝ) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hst]
    have hden_split :
        (s : ℝ) * (Real.exp 2 * ((i + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2) ^ s =
          D₀ * ((i + 1 : ℕ) : ℝ) ^ s := by
      dsimp only [D₀]
      rw [show Real.exp 2 * ((i + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 =
        (Real.exp 2 * (L : ℝ) ^ 2) * ((i + 1 : ℕ) : ℝ) by ring, mul_pow, ← mul_assoc]
    have hge := stagePalette_card_ge hH2 i
    change (((i + 1 : ℕ) : ℝ) ^ t) /
      ((s : ℝ) * (Real.exp 2 * ((i + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2) ^ s) ≤
      ((stagePalette hH2 i).card : ℝ) at hge
    rwa [hnum_split, hden_split, mul_div_mul_right _ _ hpow_pos.ne'] at hge
  have hprod_le :
      (∏ i ∈ Finset.range H, (((i + 1 : ℕ) : ℝ) ^ (t - s)) / D₀) ≤
        ∏ i ∈ Finset.range H, ((stagePalette hH2 i).card : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
  have hlhs_eq :
      (∏ i ∈ Finset.range H, (((i + 1 : ℕ) : ℝ) ^ (t - s)) / D₀) =
        ((H.factorial : ℝ) ^ (t - s)) /
          ((s : ℝ) ^ H * (Real.exp 2 * (L : ℝ) ^ 2) ^ (s * H)) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow, ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
    dsimp only [D₀]
    rw [Finset.prod_const, Finset.card_range, mul_pow, ← pow_mul]
  rwa [← hlhs_eq, Nat.cast_prod]

/-- **Recursive odd-girth amplification**: for every `r : ℕ` and `3 ≤ H`,
`minOddCycleFreeColors (r + 1) (amplificationOrder H) ≤
  H * paletteCardParam H * minOddCycleFreeColors r (H + 1)`. -/
theorem minOddCycleFreeColors_succ_amplificationOrder_le (r : ℕ) {H : ℕ} (hH : 3 ≤ H) :
    minOddCycleFreeColors (r + 1) (amplificationOrder H) ≤
      H * paletteCardParam H * minOddCycleFreeColors r (H + 1) := by
  classical
  have hH2 : 2 ≤ H := by omega
  let t := paletteCardParam H
  let q := minOddCycleFreeColors r (H + 1)
  have hK1 : 1 ≤ H * t * q :=
    Nat.mul_pos (Nat.mul_pos (by omega) (one_le_paletteCardParam hH2))
      (one_le_minOddCycleFreeColors r (H + 1))
  rw [minOddCycleFreeColors_le_iff hK1]
  obtain ⟨τ, hτ⟩ := hasOddCycleFreeEdgeColoring_minOddCycleFreeColors r (H + 1)
  obtain ⟨f, g, hf_cov⟩ := exists_coordinate_covering_maps_of_two_le hH2
  let κH := stageEdgeLabeling hH2 τ f g hf_cov H le_rfl
  have hfree := stage_invariant_odd_cycle_free hH2 τ f g hf_cov hτ H le_rfl
  let nH := Fintype.card (StageVert hH2 H)
  suffices hcol_nH : HasOddCycleFreeEdgeColoring (r + 1) nH (H * t * q) from
    hcol_nH.anti_mid (amplificationOrder_le_card_stageVert hH)
  let eVert : Fin nH ≃ StageVert hH2 H := (Fintype.equivFin (StageVert hH2 H)).symm
  let copyVert : SimpleGraph.Copy (⊤ : SimpleGraph (Fin nH)) (⊤ : SimpleGraph (StageVert hH2 H)) :=
    ⟨⟨eVert, by simp⟩, eVert.injective⟩
  let eCol : Fin (H * t) × Fin q ≃ Fin (H * t * q) := finProdFinEquiv
  refine ⟨(SimpleGraph.EdgeLabeling.pullback κH copyVert.toHom).compRight eCol, fun c ↦ ?_⟩
  let cb := eCol.symm c
  rw [← eCol.apply_symm_apply c,
    SimpleGraph.EdgeLabeling.labelGraph_compRight_of_injective _ eCol.injective cb]
  exact (hfree cb).of_isContained (copyVert.isContained_labelGraph_pullback κH cb)

/-- Asymptotic-threshold formulation of recursive odd-girth amplification
(`∀ r, ∃ H₀, ∀ H ≥ H₀, ...`). -/
theorem eventually_minOddCycleFreeColors_succ_amplificationOrder_le (r : ℕ) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      minOddCycleFreeColors (r + 1) (amplificationOrder H) ≤
        H * paletteCardParam H * minOddCycleFreeColors r (H + 1) :=
  ⟨3, fun _ hH ↦ minOddCycleFreeColors_succ_amplificationOrder_le r hH⟩

end RecursiveAmplification

end Papers.arxiv_2608_02522

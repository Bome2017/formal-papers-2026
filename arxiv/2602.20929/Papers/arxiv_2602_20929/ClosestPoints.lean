module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_20929.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Profile Vectors, Closest Points, and Dynamic Hypercube Grid

This module formalizes Section 5.3 (`Key Idea: Closest Points`, `main.tex:315-378`), the
harmonic-power sum bound used in Section 5.4 (`main.tex:396`), and the dynamic power-of-two grid
data structure and rebuild-cost analysis of Section 5.5 (`main.tex:472-478`) of Hirotaka Yoneda
and Masataka Yoneda, *Fair Division with Soft Conflicts* (`arXiv:2602.20929`).

## Main definitions

* `Papers.arxiv_2602_20929.profileVec`: `(n - 1)`-dimensional integer profile vector
  `p_g = (d_{A_1}(g) - d_{A_0}(g), ..., d_{A_{n-1}}(g) - d_{A_0}(g))` (`main.tex:320-324,470`).
* `Papers.arxiv_2602_20929.bucketCoord`, `gridKey`: hypercube subdivision mapping `[-Δ, Δ]^d`
  into `q^d` subcubes of edge length `2Δ / q` (`main.tex:377`).
* `Papers.arxiv_2602_20929.gridExpOf`, `gridQ`: power-of-two grid resolution
  `q = 2 ^ (⌊log₂ k⌋ / d)` (`main.tex:472`).
* `Papers.arxiv_2602_20929.ClosestPointsDS`: dynamic closest-points data structure maintaining
  region multisets `S_r` and heavy-region set `T = {r | |S_r| ≥ n}` (`main.tex:472-478`).

## Main results

* `Papers.arxiv_2602_20929.matching_violation_increase_le` (`lem:matching`, `main.tex:328-360`):
  if `n` chosen goods have profile vectors within coordinate spread `λ`, then every permutation
  assignment increases violations by at most `|E(A_1 ∪ ... ∪ A_n, {g_1, ..., g_n})| / n + n * λ`.
* `Papers.arxiv_2602_20929.hypercube_closest_points` (`lem:hypercube`, `main.tex:371-378`):
  among `k * n` points in `[-Δ, Δ]^d`, there exist `n` points differing by at most
  `4 * Δ * k^(-1/d)` in every coordinate (via both `q = ⌊k^(1/d)⌋` and power-of-two `gridQ d k`).
* `Papers.arxiv_2602_20929.sum_rpow_neg_inv_le`: telescoping MVT bound
  `∑_{k=1}^K k^(-1/(n-1)) ≤ 2 * K^(1 - 1/(n-1))` for `n ≥ 3`.
* `Papers.arxiv_2602_20929.sum_rebuild_rounds_le`: Equation (476) geometric bound showing total
  grid-rebuild work across `k_0` rounds is `O(k_0)`.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Algorithms.Lean

/-! ### Profile Vectors and Lemma (`lem:matching`, `main.tex:319-360`) -/

/-- `(n - 1)`-dimensional profile vector of good `g` with respect to bundles `bundles : Fin n →
Finset (Fin m)`: coordinate `j` is `d_{bundles (j+1)}(g) - d_{bundles 0}(g)` (`main.tex:322,470`).
-/
noncomputable def profileVec {n m : ℕ} (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) (hn : 0 < n) (g : Fin m) : Fin (n - 1) → ℤ :=
  fun j ↦ (degIn G (bundles ⟨j.val + 1, by omega⟩) g : ℤ) - (degIn G (bundles ⟨0, hn⟩) g : ℤ)

/-- Coordinate formula for `profileVec`. -/
theorem profileVec_apply {n m : ℕ} (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) (hn : 0 < n) (g : Fin m) (j : Fin (n - 1)) :
    profileVec G bundles hn g j =
      (degIn G (bundles ⟨j.val + 1, by omega⟩) g : ℤ) - (degIn G (bundles ⟨0, hn⟩) g : ℤ) := by
  rfl

/-- Every coordinate of `profileVec G bundles hn g` lies in `[-d(g), d(g)]`. -/
theorem abs_profileVec_le_deg {n m : ℕ} (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) (hn : 0 < n) (g : Fin m) (j : Fin (n - 1)) :
    |(profileVec G bundles hn g j : ℝ)| ≤ (deg G g : ℝ) := by
  rw [profileVec_apply]
  have h1 : (degIn G (bundles ⟨j.val + 1, by omega⟩) g : ℝ) ≤ (deg G g : ℝ) :=
    Nat.cast_le.mpr (degIn_le_deg G _ g)
  have h2 : (degIn G (bundles ⟨0, hn⟩) g : ℝ) ≤ (deg G g : ℝ) :=
    Nat.cast_le.mpr (degIn_le_deg G _ g)
  have h10 : (0 : ℝ) ≤ (degIn G (bundles ⟨j.val + 1, by omega⟩) g : ℝ) := Nat.cast_nonneg _
  have h20 : (0 : ℝ) ≤ (degIn G (bundles ⟨0, hn⟩) g : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- If every bundle has size at most `B`, every coordinate of `profileVec` lies in `[-B, B]`
(`main.tex:422`). -/
theorem abs_profileVec_le_card {n m : ℕ} (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) (hn : 0 < n) (B : ℕ)
    (hB : ∀ b : Fin n, (bundles b).card ≤ B) (g : Fin m) (j : Fin (n - 1)) :
    |(profileVec G bundles hn g j : ℝ)| ≤ (B : ℝ) := by
  rw [profileVec_apply]
  have h1 : (degIn G (bundles ⟨j.val + 1, by omega⟩) g : ℝ) ≤ (B : ℝ) :=
    Nat.cast_le.mpr ((degIn_le_card G _ g).trans (hB _))
  have h2 : (degIn G (bundles ⟨0, hn⟩) g : ℝ) ≤ (B : ℝ) :=
    Nat.cast_le.mpr ((degIn_le_card G _ g).trans (hB _))
  have h10 : (0 : ℝ) ≤ (degIn G (bundles ⟨j.val + 1, by omega⟩) g : ℝ) := Nat.cast_nonneg _
  have h20 : (0 : ℝ) ≤ (degIn G (bundles ⟨0, hn⟩) g : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- Average of a matrix entry `z i (τ i)` over all permutations `τ ∈ S_n` equals
`(1 / n) * ∑ b, z i b` (`main.tex:355-357`). -/
private theorem mul_sum_perm_apply {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * (∑ τ : Equiv.Perm (Fin n), w (τ i)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (∑ b : Fin n, w b) := by
  classical
  let fiber (b : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ τ i = b
  have hCardEq : ∀ b₁ b₂ : Fin n, (fiber b₁).card = (fiber b₂).card := by
    intro b₁ b₂
    let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun τ ↦ τ.trans (Equiv.swap b₁ b₂)
    have hfInj : Function.Injective f := fun τ₁ τ₂ hEq ↦
      Equiv.ext fun x ↦ (Equiv.swap b₁ b₂).injective (Equiv.congr_fun hEq x)
    have hImg : (fiber b₁).image f = fiber b₂ := by
      ext τ
      simp only [Finset.mem_image, fiber, Finset.mem_filter, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨τ₀, hτ₀, rfl⟩
        simp [hτ₀]
      · intro hτ
        refine ⟨τ.trans (Equiv.swap b₁ b₂), by simp [hτ], ?_⟩
        ext x
        simp
    rw [← hImg, Finset.card_image_of_injective _ hfInj]
  let c : ℕ := (fiber ⟨0, hn⟩).card
  have hFibCard : ∀ b : Fin n, (fiber b).card = c := fun b ↦ hCardEq b ⟨0, hn⟩
  have hTotalCard : n * c = Fintype.card (Equiv.Perm (Fin n)) := by
    have hPart := Finset.card_eq_sum_card_fiberwise
      (f := fun τ : Equiv.Perm (Fin n) ↦ τ i) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hPart
    rw [hPart, Finset.sum_congr rfl fun b _ ↦ hFibCard b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hSumDecomp : ∑ τ : Equiv.Perm (Fin n), w (τ i) = (c : ℝ) * ∑ b : Fin n, w b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Equiv.Perm (Fin n) ↦ τ i)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hEach : ∀ b : Fin n,
        ∑ τ ∈ fiber b, w (τ i) = (c : ℝ) * w b := fun b ↦ by
      have hCon : ∀ τ ∈ fiber b, w (τ i) = w b := fun τ hτ ↦ by
        rw [(Finset.mem_filter.mp hτ).2]
      rw [Finset.sum_congr rfl hCon, Finset.sum_const, hFibCard b, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun b _ ↦ hEach b, ← Finset.mul_sum]
  rw [hSumDecomp, ← mul_assoc]
  congr 1
  exact_mod_cast hTotalCard

/-- **Lemma (`lem:matching`, `main.tex:328-360`)**: suppose `n` distinct unallocated goods
`g 0, ..., g (n-1)` have profile vectors whose pairwise coordinate differences are at most `λ ≥ 0`.
Then for every permutation assignment `σ : Equiv.Perm (Fin n)` of these goods to pairwise-disjoint
bundles `bundles 0, ..., bundles (n-1)`, the resulting violation increase is at most
`|E(⋃_b bundles b, {g 0, ..., g (n-1)})| / n + n * λ`. -/
theorem matching_violation_increase_le {n m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m))
    (hDisjB : Pairwise fun b₁ b₂ ↦ Disjoint (bundles b₁) (bundles b₂))
    (g : Fin n ↪ Fin m) (hDisjG : ∀ i : Fin n, g i ∉ Finset.univ.biUnion bundles)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hSpread : ∀ (j : Fin (n - 1)) (i₁ i₂ : Fin n),
      (profileVec G bundles hn (g i₁) j : ℝ) - (profileVec G bundles hn (g i₂) j : ℝ) ≤ lam)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (degIn G (bundles (σ i)) (g i) : ℝ) ≤
      ((edgesBetween G (Finset.univ.biUnion bundles) (Finset.univ.image g)).ncard : ℝ) / n +
        (n : ℝ) * lam := by
  let z (i b : Fin n) : ℝ := (degIn G (bundles b) (g i) : ℝ)
  let z' (i b : Fin n) : ℝ := z i b - z i ⟨0, hn⟩
  let f (τ : Equiv.Perm (Fin n)) : ℝ := ∑ i : Fin n, z i (τ i)
  let f' (τ : Equiv.Perm (Fin n)) : ℝ := ∑ i : Fin n, z' i (τ i)
  have hfDiff : ∀ τ : Equiv.Perm (Fin n), f' τ = f τ - ∑ i : Fin n, z i ⟨0, hn⟩ := fun τ ↦ by
    simp [f', f, z', Finset.sum_sub_distrib]
  have hColSpread : ∀ (b i₁ i₂ : Fin n), z' i₁ b - z' i₂ b ≤ lam := by
    intro b i₁ i₂
    by_cases hb0 : b.val = 0
    · have hbEq : b = ⟨0, hn⟩ := Fin.ext hb0
      subst hbEq
      simp [z', hlam]
    · let j : Fin (n - 1) := ⟨b.val - 1, by omega⟩
      have hbEq : b = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hz' : ∀ i : Fin n, z' i b = (profileVec G bundles hn (g i) j : ℝ) := fun i ↦ by
        rw [profileVec_apply, hbEq]
        push_cast
        rfl
      rw [hz' i₁, hz' i₂]
      exact hSpread j i₁ i₂
  have hPairBound : ∀ τ : Equiv.Perm (Fin n), f σ ≤ f τ + (n : ℝ) * lam := by
    intro τ
    have hDiffEq : f σ - f τ = f' σ - f' τ := by
      rw [hfDiff σ, hfDiff τ]; ring
    have hReindex : ∀ ρ : Equiv.Perm (Fin n),
        f' ρ = ∑ b : Fin n, z' (ρ.symm b) b := fun ρ ↦ by
      simpa only [Equiv.apply_symm_apply] using
        (Equiv.sum_comp ρ.symm fun i ↦ z' i (ρ i)).symm
    have hLe : f' σ - f' τ ≤ (n : ℝ) * lam := by
      rw [hReindex σ, hReindex τ, ← Finset.sum_sub_distrib]
      calc ∑ b : Fin n, (z' (σ.symm b) b - z' (τ.symm b) b)
          ≤ ∑ _b : Fin n, lam := Finset.sum_le_sum fun b _ ↦ hColSpread b (σ.symm b) (τ.symm b)
        _ = (n : ℝ) * lam := by simp
    linarith
  let P : ℕ := Fintype.card (Equiv.Perm (Fin n))
  have hPPos : (0 : ℝ) < P := by
    have hNe : Nonempty (Equiv.Perm (Fin n)) := ⟨Equiv.refl _⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hAvgSum : (n : ℝ) * (∑ τ : Equiv.Perm (Fin n), f τ) =
      (P : ℝ) * (∑ i : Fin n, ∑ b : Fin n, z i b) := by
    calc (n : ℝ) * (∑ τ : Equiv.Perm (Fin n), f τ)
        = ∑ i : Fin n, (n : ℝ) * (∑ τ : Equiv.Perm (Fin n), z i (τ i)) := by
          have hSwap : ∑ τ : Equiv.Perm (Fin n), f τ =
              ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n), z i (τ i) := Finset.sum_comm
          rw [hSwap, Finset.mul_sum]
      _ = ∑ i : Fin n, (P : ℝ) * (∑ b : Fin n, z i b) :=
          Finset.sum_congr rfl fun i _ ↦ mul_sum_perm_apply hn (z i) i
      _ = (P : ℝ) * (∑ i : Fin n, ∑ b : Fin n, z i b) := (Finset.mul_sum _ _ _).symm
  have hEdgeEq : (∑ i : Fin n, ∑ b : Fin n, z i b) =
      ((edgesBetween G (Finset.univ.biUnion bundles) (Finset.univ.image g)).ncard : ℝ) := by
    have hDisjSets : Disjoint (Finset.univ.biUnion bundles) (Finset.univ.image g) := by
      refine Finset.disjoint_right.mpr fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hDisjG i
    rw [edgesBetween_ncard_eq_sum_degIn G hDisjSets,
      Finset.sum_image (fun _ _ _ _ h ↦ g.injective h)]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi := degIn_biUnion G Finset.univ bundles (fun b₁ _ b₂ _ h ↦ hDisjB h) (g i)
    dsimp only [z]
    exact_mod_cast hBi.symm
  have hSumBound : (P : ℝ) * f σ ≤ (∑ τ : Equiv.Perm (Fin n), f τ) + (P : ℝ) * ((n : ℝ) * lam) := by
    calc (P : ℝ) * f σ
        = ∑ _τ : Equiv.Perm (Fin n), f σ := by simp [P]
      _ ≤ ∑ τ : Equiv.Perm (Fin n), (f τ + (n : ℝ) * lam) :=
          Finset.sum_le_sum fun τ _ ↦ hPairBound τ
      _ = (∑ τ : Equiv.Perm (Fin n), f τ) + (P : ℝ) * ((n : ℝ) * lam) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMulN : (P : ℝ) * ((n : ℝ) * f σ) ≤
      (P : ℝ) * (((edgesBetween G (Finset.univ.biUnion bundles) (Finset.univ.image g)).ncard : ℝ) +
        (n : ℝ) * ((n : ℝ) * lam)) := by
    have h1 := mul_le_mul_of_nonneg_left hSumBound (le_of_lt hnPos)
    rw [mul_add, hAvgSum, hEdgeEq] at h1
    linarith
  have hCancelP : (n : ℝ) * f σ ≤
      ((edgesBetween G (Finset.univ.biUnion bundles) (Finset.univ.image g)).ncard : ℝ) +
        (n : ℝ) * ((n : ℝ) * lam) :=
    le_of_mul_le_mul_left hMulN hPPos
  change f σ ≤ _
  have hSub : (f σ - (n : ℝ) * lam) * (n : ℝ) ≤
      ((edgesBetween G (Finset.univ.biUnion bundles) (Finset.univ.image g)).ncard : ℝ) := by
    linarith
  have hDiv : f σ - (n : ℝ) * lam ≤
      ((edgesBetween G (Finset.univ.biUnion bundles) (Finset.univ.image g)).ncard : ℝ) / n :=
    (le_div_iff₀ hnPos).mpr hSub
  linarith

/-! ### Hypercube Subdivision and Lemma (`lem:hypercube`, `main.tex:371-378`) -/

/-- One-dimensional grid bucket coordinate mapping `x ∈ [-Δ, Δ]` into `Fin q` so that two points
in the same bucket differ by at most `2Δ / q` (`main.tex:377`). -/
noncomputable def bucketCoord (q : ℕ) (hq : 0 < q) (Δ x : ℝ) : Fin q :=
  if Δ ≤ 0 then ⟨0, hq⟩
  else ⟨min (q - 1) (Nat.floor (((x + Δ) / (2 * Δ)) * q)), by omega⟩

/-- Two points in `[-Δ, Δ]` with the same `bucketCoord` differ by at most `2Δ / q`. -/
theorem abs_sub_le_of_bucketCoord_eq {q : ℕ} (hq : 0 < q) {Δ x y : ℝ}
    (hΔ : 0 ≤ Δ) (hx : -Δ ≤ x ∧ x ≤ Δ) (hy : -Δ ≤ y ∧ y ≤ Δ)
    (hEq : bucketCoord q hq Δ x = bucketCoord q hq Δ y) :
    |x - y| ≤ 2 * Δ / q := by
  by_cases hΔ0 : Δ ≤ 0
  · have hEq0 : Δ = 0 := le_antisymm hΔ0 hΔ
    subst hEq0
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · have hΔPos : 0 < Δ := lt_of_not_ge hΔ0
    have hqPos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    let u : ℝ := (x + Δ) / (2 * Δ) * q
    let v : ℝ := (y + Δ) / (2 * Δ) * q
    have hu0 : 0 ≤ u := by
      have : 0 ≤ (x + Δ) / (2 * Δ) := div_nonneg (by linarith) (by linarith)
      exact mul_nonneg this (le_of_lt hqPos)
    have hv0 : 0 ≤ v := by
      have : 0 ≤ (y + Δ) / (2 * Δ) := div_nonneg (by linarith) (by linarith)
      exact mul_nonneg this (le_of_lt hqPos)
    have huq : u ≤ q := by
      have h1 : (x + Δ) / (2 * Δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc u = (x + Δ) / (2 * Δ) * q := rfl
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right h1 (le_of_lt hqPos)
        _ = q := one_mul _
    have hvq : v ≤ q := by
      have h1 : (y + Δ) / (2 * Δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc v = (y + Δ) / (2 * Δ) * q := rfl
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right h1 (le_of_lt hqPos)
        _ = q := one_mul _
    have hValEq : min (q - 1) ⌊u⌋₊ = min (q - 1) ⌊v⌋₊ := by
      have := congrArg Fin.val hEq
      simpa [bucketCoord, hΔ0, u, v] using this
    have huv : |u - v| ≤ 1 := by
      by_cases hlt : min (q - 1) ⌊u⌋₊ < q - 1
      · have hfu : ⌊u⌋₊ = min (q - 1) ⌊u⌋₊ := by omega
        have hfv : ⌊v⌋₊ = min (q - 1) ⌊u⌋₊ := by omega
        have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
        have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        have h3 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le hv0
        have h4 : v < (⌊v⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one v
        have hEqF : (⌊u⌋₊ : ℝ) = (⌊v⌋₊ : ℝ) := by exact_mod_cast (hfu.trans hfv.symm)
        rw [abs_le]
        constructor <;> linarith
      · have hgeU : q - 1 ≤ ⌊u⌋₊ := by omega
        have hgeV : q - 1 ≤ ⌊v⌋₊ := by omega
        have hqSub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub hq, Nat.cast_one]
        have h1 : (q : ℝ) - 1 ≤ u := by
          rw [← hqSub]
          exact (Nat.cast_le.mpr hgeU).trans (Nat.floor_le hu0)
        have h2 : (q : ℝ) - 1 ≤ v := by
          rw [← hqSub]
          exact (Nat.cast_le.mpr hgeV).trans (Nat.floor_le hv0)
        rw [abs_le]
        constructor <;> linarith
    have hDiff : u - v = (x - y) * (q / (2 * Δ)) := by
      dsimp only [u, v]
      field_simp [ne_of_gt hΔPos]
      ring
    have hScalePos : (0 : ℝ) < q / (2 * Δ) := div_pos hqPos (by linarith)
    have hAbsMul : |x - y| * (q / (2 * Δ)) ≤ 1 := by
      rw [← abs_of_pos hScalePos, ← abs_mul, ← hDiff]
      exact huv
    rw [le_div_iff₀ hqPos]
    have h1 := mul_le_mul_of_nonneg_right hAbsMul (show (0 : ℝ) ≤ 2 * Δ by linarith)
    have hEqL : |x - y| * (q / (2 * Δ)) * (2 * Δ) = |x - y| * q := by
      field_simp [ne_of_gt hΔPos]
    linarith

/-- `d`-dimensional hypercube grid key mapping `p : Fin d → ℝ` into `Fin d → Fin q`. -/
noncomputable def gridKey (d q : ℕ) (hq : 0 < q) (Δ : ℝ) (p : Fin d → ℝ) : Fin d → Fin q :=
  fun j ↦ bucketCoord q hq Δ (p j)

/-- Pigeonhole lemma on `q^d ≤ k` subcubes: among at least `k * n` points, some grid cell contains
at least `n` points (`main.tex:377`). -/
theorem exists_heavy_gridKey {α : Type*} {d q k n : ℕ}
    (hq : 0 < q) (hPow : q ^ d ≤ k) (hk : 0 < k) (hn : 0 < n) (Δ : ℝ)
    (S : Finset α) (hCard : k * n ≤ S.card) (p : α → (Fin d → ℝ)) :
    ∃ r : Fin d → Fin q,
      n ≤ (S.filter fun x ↦ gridKey d q hq Δ (p x) = r).card := by
  classical
  by_contra hAll
  push Not at hAll
  have hLePred : ∀ r : Fin d → Fin q,
      (S.filter fun x ↦ gridKey d q hq Δ (p x) = r).card ≤ n - 1 :=
    fun r ↦ by have := hAll r; omega
  have hPart := Finset.card_eq_sum_card_fiberwise
    (f := fun x ↦ gridKey d q hq Δ (p x)) (s := S) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  have hSumLe : S.card ≤ q ^ d * (n - 1) := by
    calc S.card = ∑ r : Fin d → Fin q, (S.filter fun x ↦ gridKey d q hq Δ (p x) = r).card := hPart
      _ ≤ ∑ _r : Fin d → Fin q, (n - 1) := Finset.sum_le_sum fun r _ ↦ hLePred r
      _ = Fintype.card (Fin d → Fin q) * (n - 1) := by simp
      _ = q ^ d * (n - 1) := by simp [Fintype.card_fin]
  have hStrict : q ^ d * (n - 1) < k * n := by
    calc q ^ d * (n - 1) ≤ k * (n - 1) := Nat.mul_le_mul_right _ hPow
      _ < k * n := Nat.mul_lt_mul_of_pos_left (by omega) hk
  omega

/-- Power-of-two grid exponent `e = ⌊log₂ k⌋ / d` used in Section 5.5 (`main.tex:472`). -/
def gridExpOf (d k : ℕ) : ℕ :=
  Nat.log 2 k / d

/-- `gridExpOf` is monotone in `k`. -/
theorem gridExpOf_mono {d k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : gridExpOf d k₁ ≤ gridExpOf d k₂ :=
  Nat.div_le_div_right (Nat.log_mono_right h)

/-- Power-of-two grid resolution `q = 2 ^ (⌊log₂ k⌋ / d)` (`main.tex:472`). -/
def gridQ (d k : ℕ) : ℕ :=
  2 ^ gridExpOf d k

/-- `gridQ d k` is always positive. -/
theorem gridQ_pos (d k : ℕ) : 0 < gridQ d k :=
  Nat.pow_pos (by decide : 0 < 2)

/-- `(gridQ d k) ^ d ≤ k` for all `d ≥ 1` and `k ≥ 1`. -/
theorem gridQ_pow_le {d k : ℕ} (hk : 0 < k) : (gridQ d k) ^ d ≤ k := by
  dsimp only [gridQ, gridExpOf]
  rw [← pow_mul]
  calc 2 ^ (Nat.log 2 k / d * d)
      ≤ 2 ^ Nat.log 2 k := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
    _ ≤ k := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hk)

/-- Cell width `2Δ / gridQ d k` is at most `4 * Δ * k ^ (-1/d)` for all `d ≥ 1`, `k ≥ 1`, `Δ ≥ 0`.
-/
theorem two_mul_div_gridQ_le {d k : ℕ} (hd : 0 < d) (hk : 0 < k) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    2 * Δ / (gridQ d k : ℝ) ≤ 4 * Δ * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hqPos : (0 : ℝ) < gridQ d k := Nat.cast_pos.mpr (gridQ_pos d k)
  have hUpperNat : k < (2 * gridQ d k) ^ d := by
    dsimp only [gridQ, gridExpOf]
    have hMul : 2 * 2 ^ (Nat.log 2 k / d) = 2 ^ (Nat.log 2 k / d + 1) := by
      rw [pow_succ']
    rw [hMul, ← pow_mul]
    have hExp : Nat.log 2 k + 1 ≤ (Nat.log 2 k / d + 1) * d := by
      have hdm := Nat.div_add_mod (Nat.log 2 k) d
      have hmlt := Nat.mod_lt (Nat.log 2 k) hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.log 2 k / d) d]
      omega
    calc k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
      _ ≤ 2 ^ ((Nat.log 2 k / d + 1) * d) := Nat.pow_le_pow_right (by decide) hExp
  have hUpperReal : (k : ℝ) ≤ (2 * (gridQ d k : ℝ)) ^ (d : ℝ) := by
    have hNat : (k : ℝ) ≤ ((2 * gridQ d k) ^ d : ℕ) := Nat.cast_le.mpr (le_of_lt hUpperNat)
    simpa [Real.rpow_natCast] using hNat
  have hRoot : (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * (gridQ d k : ℝ) := by
    have h1 := Real.rpow_le_rpow (le_of_lt hkPos) hUpperReal (le_of_lt (div_pos one_pos hdPos))
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (gridQ d k : ℝ)),
      mul_one_div_cancel (ne_of_gt hdPos), Real.rpow_one] at h1
    exact h1
  have hInv : 1 / (gridQ d k : ℝ) ≤ 2 * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    rw [neg_div, Real.rpow_neg (le_of_lt hkPos), ← div_eq_mul_inv]
    rw [div_le_div_iff₀ hqPos (Real.rpow_pos_of_pos hkPos _)]
    linarith
  have hMulΔ := mul_le_mul_of_nonneg_left hInv (show (0 : ℝ) ≤ 2 * Δ by linarith)
  calc 2 * Δ / (gridQ d k : ℝ) = (2 * Δ) * (1 / (gridQ d k : ℝ)) := by ring
    _ ≤ (2 * Δ) * (2 * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := hMulΔ
    _ = 4 * Δ * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by ring

/-- **Lemma (`lem:hypercube`, `main.tex:371-378`)** (using the paper's `q = ⌊k^(1/d)⌋` proof, with
explicit universal constant `4`): given `k * n` points in `[-Δ, Δ]^d` (`d ≥ 1`, `k ≥ 1`, `n ≥ 1`,
`Δ ≥ 0`), there exist `n` points whose coordinates differ by at most `4 * Δ * k^(-1/d)` in every
dimension. -/
theorem hypercube_closest_points {d k n : ℕ} (hd : 0 < d) (hk : 0 < k) (hn : 0 < n)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (p : Fin (k * n) → (Fin d → ℝ))
    (hBound : ∀ (i : Fin (k * n)) (j : Fin d), -Δ ≤ p i j ∧ p i j ≤ Δ) :
    ∃ T : Finset (Fin (k * n)),
      T.card = n ∧
        ∀ x ∈ T, ∀ y ∈ T, ∀ j : Fin d,
          |p x j - p y j| ≤ 4 * Δ * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let q : ℕ := Nat.floor ((k : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hRootGe1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hk) (le_of_lt (div_pos one_pos hdPos))
  have hqPos : 0 < q := Nat.floor_pos.mpr hRootGe1
  have hqPow : q ^ d ≤ k := by
    have hqLe : (q : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Nat.floor_le (le_trans zero_le_one hRootGe1)
    have hPowR : ((q : ℝ) ^ (d : ℝ)) ≤ ((k : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg q) hqLe (le_of_lt hdPos)
    rw [← Real.rpow_mul (le_of_lt hkPos), one_div_mul_cancel (ne_of_gt hdPos),
      Real.rpow_one, Real.rpow_natCast] at hPowR
    exact_mod_cast hPowR
  have hCellWidth : 2 * Δ / (q : ℝ) ≤ 4 * Δ * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    have hLt : (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2q : (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * (q : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqPos
      linarith
    have hqPosR : (0 : ℝ) < q := Nat.cast_pos.mpr hqPos
    have hInv : 1 / (q : ℝ) ≤ 2 * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
      rw [neg_div, Real.rpow_neg (le_of_lt hkPos), ← div_eq_mul_inv,
        div_le_div_iff₀ hqPosR (Real.rpow_pos_of_pos hkPos _)]
      linarith
    have hMul := mul_le_mul_of_nonneg_left hInv (show (0 : ℝ) ≤ 2 * Δ by linarith)
    calc 2 * Δ / (q : ℝ) = (2 * Δ) * (1 / (q : ℝ)) := by ring
      _ ≤ (2 * Δ) * (2 * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := hMul
      _ = 4 * Δ * (k : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by ring
  obtain ⟨r, hrCard⟩ := exists_heavy_gridKey hqPos hqPow hk hn Δ Finset.univ
    (by simp) p
  obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hrCard
  refine ⟨T, hTCard, fun x hx y hy j ↦ ?_⟩
  have hxEq : gridKey d q hqPos Δ (p x) = r := (Finset.mem_filter.mp (hTSub hx)).2
  have hyEq : gridKey d q hqPos Δ (p y) = r := (Finset.mem_filter.mp (hTSub hy)).2
  have hCoordEq : bucketCoord q hqPos Δ (p x j) = bucketCoord q hqPos Δ (p y j) :=
    congrFun (hxEq.trans hyEq.symm) j
  exact (abs_sub_le_of_bucketCoord_eq hqPos hΔ (hBound x j) (hBound y j) hCoordEq).trans
    hCellWidth

/-! ### Harmonic-Power Sum Bound (`main.tex:396`) -/

/-- Telescoping bound `∑_{k=1}^K k^(-1/(n-1)) ≤ 2 * K^(1 - 1/(n-1))` for every `n ≥ 3` and
`K : ℕ` (`main.tex:396`). -/
theorem sum_rpow_neg_inv_le {n : ℕ} (hn : 3 ≤ n) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
      2 * (K : ℝ) ^ (1 - (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  let α : ℝ := 1 / ((n - 1 : ℕ) : ℝ)
  have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
  have hαPos : 0 < α := by dsimp [α]; positivity
  have hαLeHalf : α ≤ 1 / 2 := by
    dsimp [α]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h1mα : 1 / 2 ≤ 1 - α := by linarith
  have h1mαPos : 0 < 1 - α := by linarith
  have hStep : ∀ k : ℕ, 1 ≤ k →
      (1 - α) * (k : ℝ) ^ (-α) ≤ (k : ℝ) ^ (1 - α) - ((k - 1 : ℕ) : ℝ) ^ (1 - α) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [Real.zero_rpow (ne_of_gt h1mαPos)]
      linarith
    · have hk1Pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkEq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
      have hLt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
      have hCont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
        fun x hx ↦ (Real.continuousAt_rpow_const x (1 - α) (Or.inl (ne_of_gt (lt_of_lt_of_le
          hk1Pos hx.1)))).continuousWithinAt
      have hDiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ (1 - α))
          (Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
        fun x hx ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (ne_of_gt (hk1Pos.trans hx.1)))).differentiableAt.differentiableWithinAt
      obtain ⟨c, hcMem, hcSlope⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ (1 - α)) hLt hCont hDiff
      have hcPos : 0 < c := hk1Pos.trans hcMem.1
      have hDerivC : deriv (fun x : ℝ ↦ x ^ (1 - α)) c = (1 - α) * c ^ (-α) := by
        have hd := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl (ne_of_gt hcPos))
        have hExp : (1 - α) - 1 = -α := by ring
        rw [hExp] at hd
        exact hd.deriv
      have hSub1 : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
      rw [hDerivC, hSub1, div_one] at hcSlope
      have hMono : (k : ℝ) ^ (-α) ≤ c ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hcPos (le_of_lt hcMem.2) (by linarith)
      have hMul := mul_le_mul_of_nonneg_left hMono (le_of_lt h1mαPos)
      linarith
  have hTele : (1 - α) * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-α) ≤ (K : ℝ) ^ (1 - α) := by
    induction K with
    | zero =>
      simp [Real.zero_rpow (ne_of_gt h1mαPos)]
    | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hNotMem : K + 1 ∉ Finset.Icc 1 K := by simp
      rw [hIcc, Finset.sum_insert hNotMem, mul_add]
      have hS := hStep (K + 1) (Nat.succ_pos K)
      simp only [Nat.add_sub_cancel] at hS
      linarith
  have hNegDiv : -(1 : ℝ) / ((n - 1 : ℕ) : ℝ) = -α := by dsimp [α]; ring
  rw [hNegDiv]
  have hNonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-α) :=
    Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hHalf := mul_le_mul_of_nonneg_right h1mα hNonneg
  linarith

/-! ### Dynamic Closest-Points Data Structure & Rebuild Cost (`main.tex:472-478`) -/

/-- Dynamic closest-points data structure from Section 5.5 (`main.tex:472-478`): maintains the
remaining goods `rem`, their physical-bundle profile vectors `profile`, the grid exponent
`gridExp` (resolution `q = 2 ^ gridExp`), the bucket map `buckets` (`S_r`), and the heavy-region
set `heavyRegions` (`T = {r | |S_r| ≥ n}`). -/
structure ClosestPointsDS (n m : ℕ) where
  /-- Current grid resolution exponent `e` (`q = 2 ^ e`). -/
  gridExp : ℕ
  /-- Half-width `Δ ≥ 0` of the enclosing hypercube `[-Δ, Δ]^(n-1)`. -/
  delta : ℝ
  /-- Currently remaining unallocated goods in the active layer. -/
  rem : Finset (Fin m)
  /-- Maintained physical-bundle profile vector for each good. -/
  profile : Fin m → (Fin (n - 1) → ℤ)
  /-- Region contents `S_r` indexed by grid cell `r : Fin (n - 1) → Fin (2 ^ gridExp)`. -/
  buckets : (Fin (n - 1) → Fin (2 ^ gridExp)) → Finset (Fin m)
  /-- Set `T = {r | |S_r| ≥ n}` of heavy regions supporting `O(1)` lookup. -/
  heavyRegions : Finset (Fin (n - 1) → Fin (2 ^ gridExp))

namespace ClosestPointsDS

/-- Cell key of a good `g` in `ds` based on its maintained integer profile vector. -/
noncomputable def cellOf {n m : ℕ} (ds : ClosestPointsDS n m) (g : Fin m) :
    Fin (n - 1) → Fin (2 ^ ds.gridExp) :=
  gridKey (n - 1) (2 ^ ds.gridExp) (Nat.pow_pos (by decide)) ds.delta
    (fun j ↦ (ds.profile g j : ℝ))

/-- Data-structure invariant matching Section 5.5 (`main.tex:474`):
`profile` tracks the exact physical-bundle `profileVec`, `buckets r` is the exact set of remaining
goods mapped to cell `r`, and `heavyRegions` is `{r | n ≤ (buckets r).card}`. -/
def Inv {n m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) (ds : ClosestPointsDS n m) : Prop :=
  (∀ g ∈ ds.rem, ds.profile g = profileVec G bundles hn g) ∧
    (∀ r, ds.buckets r = ds.rem.filter fun g ↦ ds.cellOf g = r) ∧
    (∀ r, r ∈ ds.heavyRegions ↔ n ≤ (ds.buckets r).card)

/-- Unpack the `profile` invariant from `ClosestPointsDS.Inv`. -/
theorem Inv.profile_eq {n m : ℕ} {hn : 0 < n} {G : SimpleGraph (Fin m)}
    {bundles : Fin n → Finset (Fin m)} {ds : ClosestPointsDS n m}
    (hInv : ds.Inv hn G bundles) {g : Fin m} (hg : g ∈ ds.rem) :
    ds.profile g = profileVec G bundles hn g :=
  hInv.1 g hg

/-- Build a `ClosestPointsDS` at exponent `e` from remaining set `rem` and profile map `prof`. -/
noncomputable def build {n m : ℕ} (e : ℕ) (Δ : ℝ) (rem : Finset (Fin m))
    (prof : Fin m → (Fin (n - 1) → ℤ)) : ClosestPointsDS n m := by
  classical
  let key (g : Fin m) : Fin (n - 1) → Fin (2 ^ e) :=
    gridKey (n - 1) (2 ^ e) (Nat.pow_pos (by decide)) Δ (fun j ↦ (prof g j : ℝ))
  let bkts (r : Fin (n - 1) → Fin (2 ^ e)) : Finset (Fin m) :=
    rem.filter fun g ↦ key g = r
  exact
    { gridExp := e
      delta := Δ
      rem := rem
      profile := prof
      buckets := bkts
      heavyRegions := Finset.univ.filter fun r ↦ n ≤ (bkts r).card }

/-- `gridExp` projection of `build`. -/
@[simp] theorem build_gridExp {n m : ℕ} (e : ℕ) (Δ : ℝ) (rem : Finset (Fin m))
    (prof : Fin m → (Fin (n - 1) → ℤ)) :
    (build (n := n) e Δ rem prof).gridExp = e := by rfl

/-- `delta` projection of `build`. -/
@[simp] theorem build_delta {n m : ℕ} (e : ℕ) (Δ : ℝ) (rem : Finset (Fin m))
    (prof : Fin m → (Fin (n - 1) → ℤ)) :
    (build (n := n) e Δ rem prof).delta = Δ := by rfl

/-- `rem` projection of `build`. -/
@[simp] theorem build_rem {n m : ℕ} (e : ℕ) (Δ : ℝ) (rem : Finset (Fin m))
    (prof : Fin m → (Fin (n - 1) → ℤ)) :
    (build (n := n) e Δ rem prof).rem = rem := by rfl

/-- `profile` projection of `build`. -/
@[simp] theorem build_profile {n m : ℕ} (e : ℕ) (Δ : ℝ) (rem : Finset (Fin m))
    (prof : Fin m → (Fin (n - 1) → ℤ)) :
    (build (n := n) e Δ rem prof).profile = prof := by rfl

/-- `build` satisfies `ClosestPointsDS.Inv` whenever `prof` matches `profileVec` on `rem`. -/
theorem inv_build {n m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) (e : ℕ) (Δ : ℝ) (rem : Finset (Fin m))
    (prof : Fin m → (Fin (n - 1) → ℤ))
    (hProf : ∀ g ∈ rem, prof g = profileVec G bundles hn g) :
    (build (n := n) e Δ rem prof).Inv hn G bundles := by
  dsimp only [Inv, build]
  refine ⟨hProf, fun r ↦ rfl, fun r ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Extract `n` goods from a single heavy region `r ∈ ds.heavyRegions` (guaranteed nonempty by
pigeonhole when `rem.card = k * n` and `gridExp = gridExpOf (n - 1) k`) and delete them from `ds`,
taking `n * n` ticks (`O(n)` hash updates per extracted good). -/
noncomputable def extractGroupTimed {n m : ℕ} (ds : ClosestPointsDS n m) :
    TimeM ℕ (Finset (Fin m) × ClosestPointsDS n m) := by
  classical
  let chosen : Finset (Fin m) :=
    if hT : ds.heavyRegions.Nonempty then
      let r := hT.choose
      if hCard : n ≤ (ds.buckets r).card then
        (Finset.exists_subset_card_eq hCard).choose
      else ∅
    else ∅
  let ds' := build (n := n) ds.gridExp ds.delta (ds.rem \ chosen) ds.profile
  exact do
    TimeM.tick (n * n)
    pure (chosen, ds')

/-- Specification of `extractGroupTimed`: when `ds.Inv` holds, `ds.rem.card = k * n` (`k ≥ 1`),
`ds.gridExp = gridExpOf (n - 1) k`, and all remaining profile vectors lie in `[-Δ, Δ]^(n-1)`,
`extractGroupTimed` extracts `n` goods `M_r ⊆ ds.rem` with coordinate spread at most
`4 * Δ * k ^ (-1/(n-1))`, removes them from `ds.rem`, preserves `Inv` on the remaining set, and
takes `n * n` ticks. -/
theorem extractGroupTimed_spec {n m : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) {ds : ClosestPointsDS n m}
    (hInv : ds.Inv (by omega) G bundles) {k : ℕ} (hk : 0 < k)
    (hCard : ds.rem.card = k * n) (hExp : ds.gridExp = gridExpOf (n - 1) k)
    (hΔ : 0 ≤ ds.delta)
    (hBound : ∀ g ∈ ds.rem, ∀ j : Fin (n - 1),
      -ds.delta ≤ (ds.profile g j : ℝ) ∧ (ds.profile g j : ℝ) ≤ ds.delta) :
    let res := extractGroupTimed ds
    let M := res.ret.1
    let ds' := res.ret.2
    M ⊆ ds.rem ∧
      M.card = n ∧
      ds'.rem = ds.rem \ M ∧
      ds'.gridExp = ds.gridExp ∧
      ds'.delta = ds.delta ∧
      ds'.Inv (by omega) G bundles ∧
      (∀ x ∈ M, ∀ y ∈ M, ∀ j : Fin (n - 1),
        (profileVec G bundles (by omega) x j : ℝ) - (profileVec G bundles (by omega) y j : ℝ) ≤
          4 * ds.delta * (k : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ))) ∧
      res.time = n * n := by
  classical
  have hnPos : 0 < n := by omega
  have hdPos : 0 < n - 1 := by omega
  have hqPow : (2 ^ ds.gridExp) ^ (n - 1) ≤ k := by
    rw [hExp]
    exact gridQ_pow_le hk
  have hHeavyEx : ds.heavyRegions.Nonempty := by
    obtain ⟨r, hrCard⟩ := exists_heavy_gridKey (Nat.pow_pos (by decide : 0 < 2)) hqPow hk hnPos
      ds.delta ds.rem (le_of_eq hCard.symm) (fun g j ↦ (ds.profile g j : ℝ))
    refine ⟨r, (hInv.2.2 r).mpr ?_⟩
    rw [hInv.2.1 r]
    exact hrCard
  have hrCard : n ≤ (ds.buckets hHeavyEx.choose).card := (hInv.2.2 _).mp hHeavyEx.choose_spec
  let chosen := (Finset.exists_subset_card_eq hrCard).choose
  have hChosenSubBkt : chosen ⊆ ds.buckets hHeavyEx.choose :=
    (Finset.exists_subset_card_eq hrCard).choose_spec.1
  have hChosenCard : chosen.card = n :=
    (Finset.exists_subset_card_eq hrCard).choose_spec.2
  have hChosenSubRem : chosen ⊆ ds.rem := fun x hx ↦ by
    have hb := hChosenSubBkt hx
    rw [hInv.2.1] at hb
    exact (Finset.mem_filter.mp hb).1
  have hRetEq : (extractGroupTimed ds).ret =
      (chosen, build (n := n) ds.gridExp ds.delta (ds.rem \ chosen) ds.profile) := by
    dsimp only [extractGroupTimed]
    simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left hHeavyEx, dite_eq_left hrCard, chosen]
  have hTimeEq : (extractGroupTimed ds).time = n * n := by
    simp [extractGroupTimed]
  dsimp only
  rw [hRetEq, hTimeEq]
  refine ⟨hChosenSubRem, hChosenCard, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · exact inv_build hnPos G bundles ds.gridExp ds.delta (ds.rem \ chosen) ds.profile
      fun g hg ↦ hInv.1 g (Finset.mem_sdiff.mp hg).1
  · intro x hx y hy j
    have hxb := hChosenSubBkt hx
    have hyb := hChosenSubBkt hy
    rw [hInv.2.1] at hxb hyb
    have hxCell : ds.cellOf x = hHeavyEx.choose := (Finset.mem_filter.mp hxb).2
    have hyCell : ds.cellOf y = hHeavyEx.choose := (Finset.mem_filter.mp hyb).2
    have hCoordEq :
        bucketCoord (2 ^ ds.gridExp) (Nat.pow_pos (by decide)) ds.delta (ds.profile x j : ℝ) =
        bucketCoord (2 ^ ds.gridExp) (Nat.pow_pos (by decide)) ds.delta (ds.profile y j : ℝ) :=
      congrFun (hxCell.trans hyCell.symm) j
    have hDist := abs_sub_le_of_bucketCoord_eq (Nat.pow_pos (by decide)) hΔ
      (hBound x (hChosenSubRem hx) j) (hBound y (hChosenSubRem hy) j) hCoordEq
    have hWidth : 2 * ds.delta / ((2 ^ ds.gridExp : ℕ) : ℝ) ≤
        4 * ds.delta * (k : ℝ) ^ (-(1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      have hCast : ((2 ^ ds.gridExp : ℕ) : ℝ) = (gridQ (n - 1) k : ℝ) := by
        rw [hExp, gridQ]
      rw [hCast]
      exact two_mul_div_gridQ_le hdPos hk hΔ
    have hProfX : ds.profile x = profileVec G bundles hnPos x := hInv.1 x (hChosenSubRem hx)
    have hProfY : ds.profile y = profileVec G bundles hnPos y := hInv.1 y (hChosenSubRem hy)
    rw [← hProfX, ← hProfY]
    exact (le_abs_self _).trans (hDist.trans hWidth)

/-- Rebuild `ds` to resolution `e' = gridExpOf (n - 1) k'` if `e' < ds.gridExp`, charging
`n * ds.rem.card` ticks when rebuilding and `1` tick otherwise (`main.tex:472-478`). -/
noncomputable def maybeRebuildTimed {n m : ℕ} (ds : ClosestPointsDS n m) (k' : ℕ) :
    TimeM ℕ (ClosestPointsDS n m) :=
  let e' := gridExpOf (n - 1) k'
  if 1 ≤ k' ∧ e' < ds.gridExp then do
    TimeM.tick (n * ds.rem.card)
    pure (build (n := n) e' ds.delta ds.rem ds.profile)
  else do
    TimeM.tick 1
    pure ds

/-- Specification of `maybeRebuildTimed`: preserves `rem`, `delta`, `profile`, and `Inv`, sets
`gridExp = gridExpOf (n - 1) k'` whenever `1 ≤ k'` and `gridExpOf (n - 1) k' ≤ ds.gridExp`, and
charges `n * ds.rem.card` ticks iff `1 ≤ k' ∧ gridExpOf (n - 1) k' < ds.gridExp` (else `1`). -/
theorem maybeRebuildTimed_spec {n m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin m))
    (bundles : Fin n → Finset (Fin m)) {ds : ClosestPointsDS n m}
    (hInv : ds.Inv hn G bundles) {k' : ℕ}
    (hMono : 1 ≤ k' → gridExpOf (n - 1) k' ≤ ds.gridExp) :
    let res := ds.maybeRebuildTimed k'
    let ds' := res.ret
    ds'.rem = ds.rem ∧
      ds'.delta = ds.delta ∧
      ds'.profile = ds.profile ∧
      (1 ≤ k' → ds'.gridExp = gridExpOf (n - 1) k') ∧
      ds'.Inv hn G bundles ∧
      res.time = if 1 ≤ k' ∧ gridExpOf (n - 1) k' < ds.gridExp then n * ds.rem.card else 1 := by
  dsimp only [maybeRebuildTimed]
  split_ifs with h
  · refine ⟨rfl, rfl, rfl, fun _ ↦ rfl, ?_, by simp⟩
    exact inv_build hn G bundles _ _ _ _ hInv.1
  · refine ⟨rfl, rfl, rfl, fun hk' ↦ ?_, hInv, by simp⟩
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hLe := hMono hk'
    have hNotLt : ¬ gridExpOf (n - 1) k' < ds.gridExp := fun hlt ↦ h ⟨hk', hlt⟩
    omega

end ClosestPointsDS

/-- **Equation (476) geometric rebuild bound (`main.tex:475-478`)**: as `k` decreases from `k₀` down
to `1`, the grid resolution exponent `gridExpOf d k = ⌊log₂ k⌋ / d` drops only when `k = 2^(e*d)`,
so the sum of remaining round counts `k - 1` across all rebuild steps is at most `2 * k₀`. -/
theorem sum_rebuild_rounds_le {d : ℕ} (hd : 0 < d) (k₀ : ℕ) :
    ∑ k ∈ Finset.Icc 1 k₀,
      (if 1 ≤ k - 1 ∧ gridExpOf d (k - 1) < gridExpOf d k then k - 1 else 0) ≤ 2 * k₀ := by
  by_cases hk0 : k₀ = 0
  · subst hk0
    simp
  let E : ℕ := gridExpOf d k₀
  have hDropPow : ∀ k : ℕ, 1 ≤ k - 1 → gridExpOf d (k - 1) < gridExpOf d k →
      k = 2 ^ (gridExpOf d k * d) ∧ 1 ≤ gridExpOf d k := by
    intro k hk1 hlt
    have he1 : 1 ≤ gridExpOf d k := by omega
    have hLe : 2 ^ (gridExpOf d k * d) ≤ k := by
      rw [pow_mul]
      exact gridQ_pow_le (by omega)
    refine ⟨?_, he1⟩
    by_contra hne
    have hGe : 2 ^ (gridExpOf d k * d) ≤ k - 1 := by omega
    have hLogGe : gridExpOf d k * d ≤ Nat.log 2 (k - 1) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hGe
    have hExpGe : gridExpOf d k ≤ gridExpOf d (k - 1) := by
      dsimp only [gridExpOf]
      exact (Nat.le_div_iff_mul_le hd).mpr hLogGe
    omega
  have hTermLe : ∀ k ∈ Finset.Icc 1 k₀,
      (if 1 ≤ k - 1 ∧ gridExpOf d (k - 1) < gridExpOf d k then k - 1 else 0) ≤
        ∑ e ∈ Finset.Icc 1 E, if k = 2 ^ (e * d) then 2 ^ (e * d) else 0 := by
    intro k hk
    have hkLe : k ≤ k₀ := (Finset.mem_Icc.mp hk).2
    split_ifs with hDrop
    · obtain ⟨hkPow, he1⟩ := hDropPow k hDrop.1 hDrop.2
      have heLe : gridExpOf d k ≤ E := by
        dsimp only [E, gridExpOf]
        exact Nat.div_le_div_right (Nat.log_mono_right hkLe)
      have heMem : gridExpOf d k ∈ Finset.Icc 1 E := Finset.mem_Icc.mpr ⟨he1, heLe⟩
      have hSingle := Finset.single_le_sum
        (f := fun e : ℕ ↦ if k = 2 ^ (e * d) then 2 ^ (e * d) else 0)
        (fun _ _ ↦ Nat.zero_le _) heMem
      rw [ite_eq_left hkPow] at hSingle
      omega
    · exact Nat.zero_le _
  have hSwap :
      ∑ k ∈ Finset.Icc 1 k₀, ∑ e ∈ Finset.Icc 1 E, (if k = 2 ^ (e * d) then 2 ^ (e * d) else 0) ≤
        ∑ e ∈ Finset.Icc 1 E, 2 ^ (e * d) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hGeom : ∀ m : ℕ, ∑ e ∈ Finset.Icc 1 m, 2 ^ (e * d) ≤ 2 * 2 ^ (m * d) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hStepPow : 2 * 2 ^ (m * d) ≤ 2 ^ ((m + 1) * d) := by
        have h1 : m * d + 1 ≤ (m + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        calc 2 * 2 ^ (m * d) = 2 ^ (m * d + 1) := by rw [pow_succ']
          _ ≤ 2 ^ ((m + 1) * d) := Nat.pow_le_pow_right (by decide) h1
      omega
  calc ∑ k ∈ Finset.Icc 1 k₀,
        (if 1 ≤ k - 1 ∧ gridExpOf d (k - 1) < gridExpOf d k then k - 1 else 0)
      ≤ ∑ k ∈ Finset.Icc 1 k₀,
          ∑ e ∈ Finset.Icc 1 E, (if k = 2 ^ (e * d) then 2 ^ (e * d) else 0) :=
        Finset.sum_le_sum hTermLe
    _ ≤ ∑ e ∈ Finset.Icc 1 E, 2 ^ (e * d) := hSwap
    _ ≤ 2 * 2 ^ (E * d) := hGeom E
    _ ≤ 2 * k₀ := by
        have hLe : 2 ^ (E * d) ≤ k₀ := by
          rw [pow_mul]
          exact gridQ_pow_le (Nat.pos_of_ne_zero hk0)
        exact Nat.mul_le_mul_left 2 hLe

end Papers.arxiv_2602_20929

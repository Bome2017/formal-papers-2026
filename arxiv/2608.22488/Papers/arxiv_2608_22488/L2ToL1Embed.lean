module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22488.Defs

import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.KWiseIndependent.TugOfWar
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Deterministic $\sqrt{3}$-Distortion Embedding $\ell_2^d \hookrightarrow \ell_1^{O(d^4)}$

Explicit deterministic linear embedding of $\ell_2^d$ into $\ell_1^{m}$ with $m \le 256 d^4$ and
distortion at most $\sqrt{3}$, constructed from 4-wise independent polynomial hash families over
$\mathbb{F}_{2^k}$ (`CslibFrontier.Probability.KWiseIndependent.{Polynomial,TugOfWar}`) and
Khintchine / fourth-moment lower bounds via two Cauchy–Schwarz inequalities. Used in `DetNNS` to
reduce deterministic ANN in $\ell_2^d$ to deterministic ANN in $\ell_1^{\mathrm{poly}(d)}$
(`main.tex:1235-1248`).

## Main definitions

- `l2ToL1FieldExp`, `l2ToL1Dim`: field degree $k = \max(1, \lceil \log_2(\max(2, d)) \rceil)$ and
  target dimension $m = (2^k)^4 \le 256 d^4$.
- `l2ToL1Embed`: deterministic linear map $\Phi : \ell_2^d \to \ell_1^{m}$.

## Main results

- `l2ToL1Dim_le`: dimension bound $m \le 256 d^4$ (for $d \ge 1$).
- `l2ToL1Embed_distortion`: deterministic distortion bound
  $\frac{1}{\sqrt{3}} \|x - y\|_2 \le \|\Phi(x) - \Phi(y)\|_1 \le \|x - y\|_2$.
-/

public section

namespace Papers.arxiv_2608_22488

open Cslib.Probability
open scoped BigOperators

/-- Field extension degree $k = \max(1, \lceil \log_2(\max(2, d)) \rceil)$ for
$\mathbb{F}_{2^k}$. -/
def l2ToL1FieldExp (d : ℕ) : ℕ :=
  max 1 (Nat.clog 2 (max 2 d))

/-- Target dimension $m = (2^k)^4 = O(d^4)$ of the deterministic $\ell_2^d \hookrightarrow \ell_1^m$
embedding. -/
def l2ToL1Dim (d : ℕ) : ℕ :=
  (2 ^ l2ToL1FieldExp d) ^ 4

theorem l2ToL1FieldExp_pos (d : ℕ) : 0 < l2ToL1FieldExp d := by
  unfold l2ToL1FieldExp; omega

theorem l2ToL1Dim_pos (d : ℕ) : 0 < l2ToL1Dim d := by
  unfold l2ToL1Dim; positivity

theorem le_two_pow_l2ToL1FieldExp (d : ℕ) : max 2 d ≤ 2 ^ l2ToL1FieldExp d := by
  have h1 : max 2 d ≤ 2 ^ Nat.clog 2 (max 2 d) := Nat.le_pow_clog (by norm_num) (max 2 d)
  have h2 : Nat.clog 2 (max 2 d) ≤ l2ToL1FieldExp d := le_max_right _ _
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-- Dimension upper bound `l2ToL1Dim d ≤ 256 * d ^ 4` for all `d ≥ 1`. -/
theorem l2ToL1Dim_le {d : ℕ} (hd : 1 ≤ d) : l2ToL1Dim d ≤ 256 * d ^ 4 := by
  have hclog_pos : 1 ≤ Nat.clog 2 (max 2 d) := by
    have hlt : 1 < max 2 d := by omega
    exact Nat.clog_pos (by norm_num) hlt
  have hexp : l2ToL1FieldExp d = Nat.clog 2 (max 2 d) := Nat.max_eq_right hclog_pos
  have hpow_le : 2 ^ l2ToL1FieldExp d ≤ 2 * max 2 d := by
    rw [hexp]
    have hprev : 2 ^ (Nat.clog 2 (max 2 d) - 1) < max 2 d := by
      by_contra hle
      push Not at hle
      have hclog_le := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hle
      omega
    have hmul : 2 ^ Nat.clog 2 (max 2 d) = 2 * 2 ^ (Nat.clog 2 (max 2 d) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (max 2 d) = (Nat.clog 2 (max 2 d) - 1) + 1 by omega,
        pow_succ, mul_comm]
    omega
  have hmax_le : max 2 d ≤ 2 * d := by omega
  have hbase : 2 ^ l2ToL1FieldExp d ≤ 4 * d := by omega
  unfold l2ToL1Dim
  calc (2 ^ l2ToL1FieldExp d) ^ 4 ≤ (4 * d) ^ 4 := Nat.pow_le_pow_left hbase 4
    _ = 256 * d ^ 4 := by ring

private theorem galoisField_two_card (k : ℕ) (hk : k ≠ 0) [Fintype (GaloisField 2 k)] :
    Fintype.card (GaloisField 2 k) = 2 ^ k := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 k hk

/-- Canonical enumeration `GaloisField 2 k ≃ Fin (2 ^ k)` for `k = l2ToL1FieldExp d`. -/
private noncomputable def gfEquivFin (d : ℕ) :
    GaloisField 2 (l2ToL1FieldExp d) ≃ Fin (2 ^ l2ToL1FieldExp d) := by
  let _ : Fintype (GaloisField 2 (l2ToL1FieldExp d)) :=
    Fintype.ofFinite (GaloisField 2 (l2ToL1FieldExp d))
  exact Fintype.equivFinOfCardEq
    (galoisField_two_card (l2ToL1FieldExp d) (l2ToL1FieldExp_pos d).ne')

/-- Balanced `±1` sign map on `GaloisField 2 (l2ToL1FieldExp d)`. -/
private noncomputable def gfSign (d : ℕ) :
    GaloisField 2 (l2ToL1FieldExp d) → ℝ :=
  fun y => if (gfEquivFin d y).val < 2 ^ (l2ToL1FieldExp d - 1) then (1 : ℝ) else -1

private theorem gfSign_sq (d : ℕ)
    (y : GaloisField 2 (l2ToL1FieldExp d)) : gfSign d y ^ 2 = 1 := by
  unfold gfSign
  split_ifs <;> norm_num

private theorem gfSign_expect_zero (d : ℕ) [Fintype (GaloisField 2 (l2ToL1FieldExp d))] :
    𝔼 y : GaloisField 2 (l2ToL1FieldExp d), gfSign d y = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  suffices hsum : ∑ y : GaloisField 2 (l2ToL1FieldExp d), gfSign d y = 0 by
    rw [hsum, zero_div]
  have hk_pos : 1 ≤ l2ToL1FieldExp d := l2ToL1FieldExp_pos d
  have h2k : 2 ^ l2ToL1FieldExp d = 2 ^ (l2ToL1FieldExp d - 1) + 2 ^ (l2ToL1FieldExp d - 1) := by
    have : 2 ^ l2ToL1FieldExp d = 2 * 2 ^ (l2ToL1FieldExp d - 1) := by
      conv_lhs => rw [show l2ToL1FieldExp d = (l2ToL1FieldExp d - 1) + 1 by omega,
        pow_succ, mul_comm]
    omega
  rw [← Equiv.sum_comp (gfEquivFin d).symm]
  have hsim : ∑ t : Fin (2 ^ l2ToL1FieldExp d), gfSign d ((gfEquivFin d).symm t) =
      ∑ t : Fin (2 ^ l2ToL1FieldExp d),
        (if t.val < 2 ^ (l2ToL1FieldExp d - 1) then (1 : ℝ) else -1) := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [gfSign]
  rw [hsim, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_neg_one]
  set k := l2ToL1FieldExp d
  have hlt_card : (Finset.univ.filter (fun t : Fin (2 ^ k) => t.val < 2 ^ (k - 1))).card =
      2 ^ (k - 1) := by
    have hbij : (Finset.univ.filter (fun t : Fin (2 ^ k) => t.val < 2 ^ (k - 1))).card =
        (Finset.univ : Finset (Fin (2 ^ (k - 1)))).card := by
      refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.1 ht).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (congrArg (Fin.val (n := 2 ^ (k - 1))) heq))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
    simpa using hbij
  have hge_card : (Finset.univ.filter (fun t : Fin (2 ^ k) => ¬ t.val < 2 ^ (k - 1))).card =
      2 ^ (k - 1) := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ k))))
      (fun t : Fin (2 ^ k) => t.val < 2 ^ (k - 1))
    simp only [Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  rw [hlt_card, hge_card]
  ring

/-- Canonical enumeration `Fin (l2ToL1Dim d) ≃ (Fin 4 → GaloisField 2 (l2ToL1FieldExp d))`. -/
private noncomputable def seedEquiv (d : ℕ) :
    Fin (l2ToL1Dim d) ≃ (Fin 4 → GaloisField 2 (l2ToL1FieldExp d)) := by
  let _ : Fintype (GaloisField 2 (l2ToL1FieldExp d)) :=
    Fintype.ofFinite (GaloisField 2 (l2ToL1FieldExp d))
  have hcard : Fintype.card (Fin 4 → GaloisField 2 (l2ToL1FieldExp d)) = l2ToL1Dim d := by
    rw [Fintype.card_fun, Fintype.card_fin,
      galoisField_two_card (l2ToL1FieldExp d) (l2ToL1FieldExp_pos d).ne']
    rfl
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- Explicit deterministic linear embedding $\Phi : \ell_2^d \to \ell_1^{m}$ ($m = O(d^4)$)
built from 4-wise independent polynomial hashing over $\mathbb{F}_{2^k}$. -/
noncomputable def l2ToL1Embed (d : ℕ) (x : L2 d) : L1 (l2ToL1Dim d) :=
  let emb : Fin d → GaloisField 2 (l2ToL1FieldExp d) := fun j =>
    (gfEquivFin d).symm ⟨j.val, lt_of_lt_of_le j.isLt ((le_max_right 2 d).trans
      (le_two_pow_l2ToL1FieldExp d))⟩
  WithLp.toLp 1 (fun s : Fin (l2ToL1Dim d) =>
    ((l2ToL1Dim d : ℝ)⁻¹) *
      ∑ j : Fin d, x j * gfSign d (polynomialHash (seedEquiv d s) (emb j)))

/-- Linearity of `l2ToL1Embed` on differences. -/
theorem l2ToL1Embed_sub (d : ℕ) (x y : L2 d) :
    l2ToL1Embed d (x - y) = l2ToL1Embed d x - l2ToL1Embed d y := by
  ext s
  simp only [l2ToL1Embed, PiLp.sub_apply, WithLp.ofLp_toLp]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

/-- Deterministic $\sqrt{3}$-distortion guarantee:
$\frac{1}{\sqrt{3}} \|x - y\|_2 \le \|\Phi(x) - \Phi(y)\|_1 \le \|x - y\|_2$. -/
theorem l2ToL1Embed_distortion (d : ℕ) (x y : L2 d) :
    dist x y / Real.sqrt 3 ≤ dist (l2ToL1Embed d x) (l2ToL1Embed d y) ∧
      dist (l2ToL1Embed d x) (l2ToL1Embed d y) ≤ dist x y := by
  let : Fintype (GaloisField 2 (l2ToL1FieldExp d)) :=
    Fintype.ofFinite (GaloisField 2 (l2ToL1FieldExp d))
  let : DecidableEq (GaloisField 2 (l2ToL1FieldExp d)) := Classical.decEq _
  let F := GaloisField 2 (l2ToL1FieldExp d)
  let M : ℕ := l2ToL1Dim d
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast l2ToL1Dim_pos d
  let emb : Fin d → F := fun j =>
    (gfEquivFin d).symm ⟨j.val, lt_of_lt_of_le j.isLt ((le_max_right 2 d).trans
      (le_two_pow_l2ToL1FieldExp d))⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have h1 := (gfEquivFin d).symm.injective h
    exact Fin.ext (congrArg (Fin.val (n := 2 ^ l2ToL1FieldExp d)) h1)
  set v : L2 d := x - y
  let Z : (Fin 4 → F) → ℝ := fun h => ∑ j : Fin d, v j * gfSign d (polynomialHash h (emb j))
  have hcard : Fintype.card (Fin 4 → F) = M := by
    rw [Fintype.card_fun, Fintype.card_fin,
      galoisField_two_card (l2ToL1FieldExp d) (l2ToL1FieldExp_pos d).ne']
    rfl
  have hexp_eq : ∀ f : (Fin 4 → F) → ℝ, 𝔼 h : Fin 4 → F, f h = (∑ h, f h) / (M : ℝ) := fun f => by
    rw [Fintype.expect_eq_sum_div_card, hcard]
  -- Rewrite the `ℓ₁` distance as `𝔼 h, |Z h|`.
  have hdist_l1 : dist (l2ToL1Embed d x) (l2ToL1Embed d y) = 𝔼 h : Fin 4 → F, |Z h| := by
    have hsub := l2ToL1Embed_sub d x y
    rw [dist_l1_eq_sum]
    have hcoord : ∀ s : Fin M, |(l2ToL1Embed d x) s - (l2ToL1Embed d y) s| =
        (M : ℝ)⁻¹ * |Z (seedEquiv d s)| := by
      intro s
      have hs : (l2ToL1Embed d x) s - (l2ToL1Embed d y) s = (l2ToL1Embed d v) s := by
        have := congrArg (fun z : L1 M => z s) hsub.symm
        simpa [PiLp.sub_apply] using this
      rw [hs]
      simp only [l2ToL1Embed, WithLp.ofLp_toLp, abs_mul,
        abs_of_pos (inv_pos.2 (by exact_mod_cast l2ToL1Dim_pos d : (0 : ℝ) < (l2ToL1Dim d : ℝ))),
        Z, emb, M]
    simp_rw [hcoord, ← Finset.mul_sum]
    rw [hexp_eq, Equiv.sum_comp (seedEquiv d) (fun h => |Z h|), div_eq_inv_mul]
  -- Second and fourth moments via 4-wise independent polynomial hashing (`CslibFrontier`).
  have hh4 : IsKWiseIndependentHash 4 (fun (h : Fin 4 → F) (j : Fin d) =>
      polynomialHash h (emb j)) :=
    (isKWiseIndependentHash_polynomialHash (F := F) 4).comp hemb_inj
  have hε_sq : ∀ z : F, gfSign d z ^ 2 = 1 := gfSign_sq d
  have hε_zero : 𝔼 z : F, gfSign d z = 0 := gfSign_expect_zero d
  have hmom2 : 𝔼 h : Fin 4 → F, (Z h) ^ 2 = dist x y ^ 2 := by
    have h := (hh4.mono (by decide : 2 ≤ 4)).expect_sq_sum_mul_sign hε_sq hε_zero
      Finset.univ (fun j : Fin d => v j)
    rw [dist_l2_sq_eq_sum]
    simpa [Z, v, PiLp.sub_apply] using h
  have hmom4 : 𝔼 h : Fin 4 → F, (Z h) ^ 4 ≤ 3 * (dist x y ^ 2) ^ 2 := by
    have h := hh4.expect_sum_mul_sign_pow_four hε_sq hε_zero
      Finset.univ (fun j : Fin d => v j)
    have hsum_sq : ∑ j : Fin d, (v j) ^ 2 = dist x y ^ 2 := by
      rw [dist_l2_sq_eq_sum]; rfl
    have hpow4_nn : 0 ≤ ∑ j : Fin d, (v j) ^ 4 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hZ : 𝔼 h : Fin 4 → F, (Z h) ^ 4 =
        3 * (∑ j : Fin d, (v j) ^ 2) ^ 2 - 2 * ∑ j : Fin d, (v j) ^ 4 := by
      simpa [Z] using h
    rw [hZ, hsum_sq]
    linarith
  set S1 : ℝ := ∑ h : Fin 4 → F, |Z h|
  set S2 : ℝ := ∑ h : Fin 4 → F, (Z h) ^ 2
  set S3 : ℝ := ∑ h : Fin 4 → F, |Z h| ^ 3
  set S4 : ℝ := ∑ h : Fin 4 → F, (Z h) ^ 4
  have hE1 : 𝔼 h : Fin 4 → F, |Z h| = S1 / (M : ℝ) := hexp_eq _
  have hS2_eq : S2 = (M : ℝ) * dist x y ^ 2 := by
    have h := hmom2; rw [hexp_eq] at h
    exact (div_eq_iff hM_pos.ne').1 h |>.trans (mul_comm _ _)
  have hS4_le : S4 ≤ 3 * (M : ℝ) * (dist x y ^ 2) ^ 2 := by
    have h := hmom4; rw [hexp_eq] at h
    have h1 := (div_le_iff₀ hM_pos).1 h
    linarith
  rw [hdist_l1, hE1]
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  -- Upper bound: `(S1 / M)^2 ≤ S2 / M = dist x y ^ 2` by Cauchy–Schwarz.
  have hupper : S1 / (M : ℝ) ≤ dist x y := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 → F))
      (fun _ => (1 : ℝ)) (fun h => |Z h|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      mul_one, sq_abs] at hcs
    have hsq : (S1 / (M : ℝ)) ^ 2 ≤ dist x y ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hM_pos)]
      have h1 : (M : ℝ) * S2 = dist x y ^ 2 * (M : ℝ) ^ 2 := by rw [hS2_eq]; ring
      linarith
    have hdiv_nn : 0 ≤ S1 / (M : ℝ) := div_nonneg hS1_nn hM_pos.le
    nlinarith [dist_nonneg (x := x) (y := y)]
  -- Lower bound: `dist x y / √3 ≤ S1 / M` via two Cauchy–Schwarz inequalities.
  have hlower : dist x y / Real.sqrt 3 ≤ S1 / (M : ℝ) := by
    by_cases h0 : dist x y = 0
    · rw [h0, zero_div]; exact div_nonneg hS1_nn hM_pos.le
    · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 → F))
          (fun h => Real.sqrt |Z h|) (fun h => |Z h| * Real.sqrt |Z h|)
        have hlhs : ∑ h : Fin 4 → F, Real.sqrt |Z h| * (|Z h| * Real.sqrt |Z h|) = S2 := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          calc Real.sqrt |Z h| * (|Z h| * Real.sqrt |Z h|)
              = |Z h| * (Real.sqrt |Z h| * Real.sqrt |Z h|) := by ring
            _ = |Z h| * |Z h| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
            _ = (Z h) ^ 2 := by rw [← sq, sq_abs]
        have hr1 : ∑ h : Fin 4 → F, (Real.sqrt |Z h|) ^ 2 = S1 :=
          Finset.sum_congr rfl (fun h _ => Real.sq_sqrt (abs_nonneg _))
        have hr2 : ∑ h : Fin 4 → F, (|Z h| * Real.sqrt |Z h|) ^ 2 = S3 := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
          ring
        rwa [hlhs, hr1, hr2] at h
      have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4 → F))
          (fun h => |Z h|) (fun h => (Z h) ^ 2)
        have hlhs : ∑ h : Fin 4 → F, |Z h| * (Z h) ^ 2 = S3 := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [← sq_abs (Z h)]; ring
        have hr1 : ∑ h : Fin 4 → F, |Z h| ^ 2 = S2 :=
          Finset.sum_congr rfl (fun h _ => sq_abs _)
        have hr2 : ∑ h : Fin 4 → F, ((Z h) ^ 2) ^ 2 = S4 :=
          Finset.sum_congr rfl (fun h _ => by ring)
        rwa [hlhs, hr1, hr2] at h
      have hS2_pos : 0 < S2 := by rw [hS2_eq]; positivity
      have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg (fun _ _ => by positivity)
      have hpow4 : S2 ^ 4 ≤ S1 ^ 2 * S2 * S4 := by
        have h1 : (S2 ^ 2) ^ 2 ≤ (S1 * S3) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        have h2 : (S1 * S3) ^ 2 = S1 ^ 2 * S3 ^ 2 := mul_pow S1 S3 2
        have h3 : S1 ^ 2 * S3 ^ 2 ≤ S1 ^ 2 * (S2 * S4) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S1)
        linarith [show (S2 ^ 2) ^ 2 = S2 ^ 4 by ring,
          show S1 ^ 2 * (S2 * S4) = S1 ^ 2 * S2 * S4 by ring]
      have hpow4_bound : S2 ^ 4 ≤ 3 * S1 ^ 2 * (M : ℝ) ^ 2 * (dist x y ^ 2) ^ 3 := by
        have h1 : S1 ^ 2 * S2 * S4 ≤ S1 ^ 2 * S2 * (3 * (M : ℝ) * (dist x y ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hS4_le (mul_nonneg (sq_nonneg S1) hS2_pos.le)
        have h2 : S1 ^ 2 * S2 * (3 * (M : ℝ) * (dist x y ^ 2) ^ 2) =
            3 * S1 ^ 2 * (M : ℝ) ^ 2 * (dist x y ^ 2) ^ 3 := by rw [hS2_eq]; ring
        linarith
      have hS2_4 : S2 ^ 4 = (M : ℝ) ^ 4 * (dist x y ^ 2) ^ 4 := by rw [hS2_eq]; ring
      rw [hS2_4] at hpow4_bound
      have hcancel : (M : ℝ) ^ 2 * dist x y ^ 2 ≤ 3 * S1 ^ 2 := by
        have hpos_fac : 0 < (M : ℝ) ^ 2 * (dist x y ^ 2) ^ 3 := by positivity
        have hrew : (M : ℝ) ^ 4 * (dist x y ^ 2) ^ 4 =
            ((M : ℝ) ^ 2 * dist x y ^ 2) * ((M : ℝ) ^ 2 * (dist x y ^ 2) ^ 3) := by ring
        have hrew2 : 3 * S1 ^ 2 * (M : ℝ) ^ 2 * (dist x y ^ 2) ^ 3 =
            (3 * S1 ^ 2) * ((M : ℝ) ^ 2 * (dist x y ^ 2) ^ 3) := by ring
        rw [hrew, hrew2] at hpow4_bound
        exact le_of_mul_le_mul_right hpow4_bound hpos_fac
      have hsq_le : (dist x y / Real.sqrt 3) ^ 2 ≤ (S1 / (M : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos hM_pos)]
        linarith
      have hdiv_nn : 0 ≤ S1 / (M : ℝ) := div_nonneg hS1_nn hM_pos.le
      have hsqrt_nn : 0 ≤ dist x y / Real.sqrt 3 := div_nonneg hd_pos.le (Real.sqrt_nonneg 3)
      nlinarith
  exact ⟨hlower, hupper⟩

end Papers.arxiv_2608_22488

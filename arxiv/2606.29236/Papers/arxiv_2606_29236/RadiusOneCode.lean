module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Van Khu Vu, "Near-Optimal
   Covering Sequences", arXiv:2606.29236, https://arxiv.org/abs/2606.29236. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29236.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Section 2 (Part 1): De Bruijn Existence, Parameters, and the Radius-One Additive Code

This module formalizes Lemma 2.1 (`lem:debruijn`), the parameter definitions `rParam` ($r_q(m)$)
and `kParam` ($k = m - r_q(m)$), the de Bruijn-derived feedback coefficients `lfsrCoeffs`, the
additive parity-check code `radiusOneCode` ($\mathcal{C}_m$) over $\mathbb{Z}_q$, and
Proposition 2.2 (`prop:radius-one-code`) of Hoang Ta and Van Khu Vu,
*Near-Optimal Covering Sequences* (`arXiv:2606.29236`).

## Main declarations

* `exists_deBruijn_zmod`, `exists_deBruijn_zmod_zero_eq_one` (Lemma 2.1, `lem:debruijn`).
* `rParam`, `kParam`, `rParam_pos`, `rParam_le_bound`, `lt_rParam_succ_bound`,
  `coeff_fits`, `two_le_kParam`.
* `lfsrCoeffs`, `lfsrCoeffs_zero`, `radiusOneCode`, `radiusOneParityCheck`.
* `card_radiusOneCode`, `coveringRadius_radiusOneCode_le_one`
  (Proposition 2.2, `prop:radius-one-code`).
-/

public section

namespace Papers.arxiv_2606_29236

open Finset Function Matrix TauCeti

/-! ### De Bruijn existence over `ZMod q` (Lemma 2.1, `lem:debruijn`) -/

section DeBruijnLemma

/-- Lemma 2.1 (`lem:debruijn`): for every `q ≥ 2` and `r ≥ 1`, there exists a cyclic sequence
$B = (b_t)_{t \in \mathbb{Z}_{q^r}}$ over $\mathbb{Z}_q$ such that
$t \mapsto (b_t, b_{t+1}, \ldots, b_{t+r-1})$ is a bijection $\mathbb{Z}_{q^r} \to \mathbb{Z}_q^r$.
-/
theorem exists_deBruijn_zmod (q r : ℕ) (hq : 2 ≤ q) :
    ∃ b : ZMod (q ^ r) → ZMod q,
      Function.Bijective (fun t : ZMod (q ^ r) ↦
        fun j : Fin r ↦ b (t + (j.1 : ZMod (q ^ r)))) := by
  have : NeZero q := ⟨by omega⟩
  have hqr_pos : 0 < q ^ r := Nat.pow_pos (by omega)
  have : NeZero (q ^ r) := ⟨Nat.ne_of_gt hqr_pos⟩
  obtain ⟨u, hulen, hupos, hbij⟩ := List.exists_isDeBruijnSequence (ZMod q) r
  have hlen : u.length = q ^ r := by simpa [ZMod.card] using hulen
  let b : ZMod (q ^ r) → ZMod q := fun t ↦ u[t.val]'(by rw [hlen]; exact t.val_lt)
  refine ⟨b, ?_⟩
  let e : ZMod (q ^ r) ≃ Fin u.length :=
    { toFun := fun t ↦ ⟨t.val, by rw [hlen]; exact t.val_lt⟩
      invFun := fun i ↦ (i.1 : ZMod (q ^ r))
      left_inv := fun t ↦ by simp
      right_inv := fun i ↦ Fin.ext (by
        dsimp
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlen ▸ i.2)]) }
  have hcomp :
      (fun t : ZMod (q ^ r) ↦ fun j : Fin r ↦ b (t + (j.1 : ZMod (q ^ r)))) =
      (fun i : Fin u.length ↦
        fun j : Fin r ↦ u[(i.1 + j.1) % u.length]'(Nat.mod_lt _ hupos)) ∘ e := by
    funext t j
    simp only [Function.comp_apply, b, e, Equiv.coe_fn_mk]
    congr 1
    rw [hlen, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hcomp]
  exact hbij.comp e.bijective

/-- Shifted version of Lemma 2.1: after a cyclic shift, we may assume $b_0 = 1$. -/
theorem exists_deBruijn_zmod_zero_eq_one (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ∃ b : ZMod (q ^ r) → ZMod q,
      b 0 = 1 ∧
      Function.Bijective (fun t : ZMod (q ^ r) ↦
        fun j : Fin r ↦ b (t + (j.1 : ZMod (q ^ r)))) := by
  obtain ⟨b, hbij⟩ := exists_deBruijn_zmod q r hq
  obtain ⟨t₀, ht₀⟩ := hbij.2 (fun _ ↦ (1 : ZMod q))
  refine ⟨fun t ↦ b (t + t₀), ?_, ?_⟩
  · have h0 := congrFun ht₀ ⟨0, hr⟩
    simpa using h0
  · have hcomp :
        (fun t : ZMod (q ^ r) ↦ fun j : Fin r ↦ b (t + (j.1 : ZMod (q ^ r)) + t₀)) =
        (fun t : ZMod (q ^ r) ↦ fun j : Fin r ↦ b (t + (j.1 : ZMod (q ^ r)))) ∘
          (Equiv.addRight t₀) := by
      funext t j
      change b (t + (j.1 : ZMod (q ^ r)) + t₀) = b (t + t₀ + (j.1 : ZMod (q ^ r)))
      rw [add_right_comm]
    rw [hcomp]
    exact hbij.comp (Equiv.addRight t₀).bijective

end DeBruijnLemma

/-! ### Parameters `r_q(m)` and `k = m - r_q(m)` (`eq:def-r-k`, `eq:r-inequalities`) -/

section Parameters

/-- The parameter $r = r_q(m) = \max \{ j \ge 1 : q^j + 2j - 1 \le m \}$ (`eq:def-r-k`). -/
def rParam (q m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun j ↦ 1 ≤ j ∧ q ^ j + 2 * j - 1 ≤ m).sup id

/-- The register length $k = m - r_q(m)$ (`eq:def-r-k`). -/
def kParam (q m : ℕ) : ℕ :=
  m - rParam q m

/-- Definitional unfolding of `rParam`. -/
theorem rParam_def (q m : ℕ) :
    rParam q m =
      ((Finset.range (m + 1)).filter fun j ↦ 1 ≤ j ∧ q ^ j + 2 * j - 1 ≤ m).sup id := by
  rfl

/-- Definitional unfolding of `kParam`. -/
theorem kParam_def (q m : ℕ) : kParam q m = m - rParam q m := by rfl

private lemma mem_rParam_filter_one {q m : ℕ} (hm : q + 1 ≤ m) :
    1 ∈ (Finset.range (m + 1)).filter fun j ↦ 1 ≤ j ∧ q ^ j + 2 * j - 1 ≤ m := by
  simp only [Finset.mem_filter, Finset.mem_range, pow_one]
  omega

private lemma rParam_mem_filter {q m : ℕ} (hm : q + 1 ≤ m) :
    rParam q m ∈ (Finset.range (m + 1)).filter fun j ↦ 1 ≤ j ∧ q ^ j + 2 * j - 1 ≤ m := by
  set S := (Finset.range (m + 1)).filter fun j ↦ 1 ≤ j ∧ q ^ j + 2 * j - 1 ≤ m
  have hne : S.Nonempty := ⟨1, mem_rParam_filter_one hm⟩
  have hmem := Finset.exists_mem_eq_sup S hne id
  obtain ⟨j, hj, hsup⟩ := hmem
  rw [rParam_def, hsup]
  exact hj

/-- For `m ≥ q + 1`, $1 \le r_q(m)$. -/
theorem rParam_pos {q m : ℕ} (hm : q + 1 ≤ m) : 1 ≤ rParam q m :=
  ((Finset.mem_filter.mp (rParam_mem_filter hm)).2).1

/-- First inequality of (`eq:r-inequalities`): $q^{r_q(m)} + 2 r_q(m) - 1 \le m$. -/
theorem rParam_le_bound {q m : ℕ} (hm : q + 1 ≤ m) :
    q ^ rParam q m + 2 * rParam q m - 1 ≤ m :=
  ((Finset.mem_filter.mp (rParam_mem_filter hm)).2).2

/-- In particular, $q^{r_q(m)} \le m$ for `m ≥ q + 1`. -/
theorem pow_rParam_le {q m : ℕ} (hm : q + 1 ≤ m) : q ^ rParam q m ≤ m := by
  have h1 := rParam_pos hm
  have h2 := rParam_le_bound hm
  omega

/-- $r_q(m) \le m$ for `m ≥ q + 1`. -/
theorem rParam_le_m {q m : ℕ} (hm : q + 1 ≤ m) : rParam q m ≤ m := by
  have hmem := Finset.mem_filter.mp (rParam_mem_filter hm)
  rw [Finset.mem_range] at hmem
  omega

/-- $r_q(m) + k = m$ for `m ≥ q + 1`. -/
theorem rParam_add_kParam {q m : ℕ} (hm : q + 1 ≤ m) : rParam q m + kParam q m = m := by
  rw [kParam_def]
  exact Nat.add_sub_of_le (rParam_le_m hm)

/-- Second inequality of (`eq:r-inequalities`): $m < q^{r_q(m) + 1} + 2 r_q(m) + 1$. -/
theorem lt_rParam_succ_bound {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    m < q ^ (rParam q m + 1) + 2 * rParam q m + 1 := by
  by_contra hle
  push Not at hle
  have hr_lt : rParam q m + 1 < m + 1 := by
    have hpow : 1 ≤ q ^ (rParam q m + 1) := Nat.one_le_pow _ _ (by omega)
    have hr1 : 1 ≤ rParam q m := rParam_pos hm
    omega
  have hmem : rParam q m + 1 ∈
      (Finset.range (m + 1)).filter fun j ↦ 1 ≤ j ∧ q ^ j + 2 * j - 1 ≤ m := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hr_lt, by omega, by omega⟩
  have hsup : rParam q m + 1 ≤ rParam q m := by
    rw [rParam_def]
    exact Finset.le_sup (f := id) hmem
  omega

/-- Equation (`eq:coefficient-fits`): $q^r + r - 2 \le k - 1$. -/
theorem coeff_fits {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    q ^ rParam q m + rParam q m - 2 ≤ kParam q m - 1 := by
  have h1 := rParam_pos hm
  have h2 := rParam_le_bound hm
  have h3 : 2 ≤ q ^ rParam q m := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ rParam q m := Nat.pow_le_pow_right (by omega) h1
  rw [kParam_def]
  omega

/-- For `q ≥ 2` and `m ≥ q + 1`, the register length satisfies $2 \le k$. -/
theorem two_le_kParam {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m) : 2 ≤ kParam q m := by
  have h1 := rParam_pos hm
  have h2 := rParam_le_bound hm
  have h3 : 2 ≤ q ^ rParam q m := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ rParam q m := Nat.pow_le_pow_right (by omega) h1
  rw [kParam_def]
  omega

end Parameters

/-! ### Feedback coefficients and the radius-one additive code (`eq:coefficients`, `eq:def-Cm`) -/

section RadiusOneCodeDefs

/-- A fixed de Bruijn sequence of order $r_q(m)$ over $\mathbb{Z}_q$ with $b_0 = 1$. -/
noncomputable def chosenDeBruijn (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    ZMod (q ^ rParam q m) → ZMod q :=
  Classical.choose (exists_deBruijn_zmod_zero_eq_one q (rParam q m) hq (rParam_pos hm))

/-- The chosen de Bruijn sequence satisfies $b_0 = 1$. -/
theorem chosenDeBruijn_zero (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    chosenDeBruijn q m hq hm 0 = 1 :=
  (Classical.choose_spec (exists_deBruijn_zmod_zero_eq_one q (rParam q m) hq (rParam_pos hm))).1

/-- The length-$r_q(m)$ cyclic windows of `chosenDeBruijn` biject onto $\mathbb{Z}_q^{r_q(m)}$. -/
theorem chosenDeBruijn_bijective (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Function.Bijective (fun t : ZMod (q ^ rParam q m) ↦
      fun j : Fin (rParam q m) ↦ chosenDeBruijn q m hq hm (t + (j.1 : ZMod (q ^ rParam q m)))) :=
  (Classical.choose_spec (exists_deBruijn_zmod_zero_eq_one q (rParam q m) hq (rParam_pos hm))).2

/-- The feedback / parity-check coefficients $a_0, \ldots, a_{k-1} \in \mathbb{Z}_q$
(`eq:coefficients`). -/
noncomputable def lfsrCoeffs (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Fin (kParam q m) → ZMod q :=
  fun j ↦
    if j.1 ≤ q ^ rParam q m + rParam q m - 2 then
      chosenDeBruijn q m hq hm (j.1 : ZMod (q ^ rParam q m))
    else 0

/-- Pointwise evaluation of `lfsrCoeffs` in the copied de Bruijn block. -/
theorem lfsrCoeffs_of_le (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) (j : Fin (kParam q m))
    (hj : j.1 ≤ q ^ rParam q m + rParam q m - 2) :
    lfsrCoeffs q m hq hm j = chosenDeBruijn q m hq hm (j.1 : ZMod (q ^ rParam q m)) := by
  simp [lfsrCoeffs, hj]

/-- Pointwise evaluation of `lfsrCoeffs` in the zero-padded suffix. -/
theorem lfsrCoeffs_of_gt (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) (j : Fin (kParam q m))
    (hj : q ^ rParam q m + rParam q m - 2 < j.1) :
    lfsrCoeffs q m hq hm j = 0 := by
  have hnot : ¬ j.1 ≤ q ^ rParam q m + rParam q m - 2 := by omega
  simp [lfsrCoeffs, hnot]

/-- The leading feedback coefficient satisfies $a_0 = b_0 = 1$. -/
theorem lfsrCoeffs_zero (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    lfsrCoeffs q m hq hm ⟨0, by have := two_le_kParam hq hm; omega⟩ = 1 := by
  rw [lfsrCoeffs_of_le q m hq hm _ (Nat.zero_le _)]
  simpa using chosenDeBruijn_zero q m hq hm

/-- The additive code $\mathcal{C}_m \le \mathbb{Z}_q^m$ defined by the $r$ consecutive parity
checks (`eq:def-Cm`). -/
noncomputable def radiusOneCode (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Submodule (ZMod q) (Fin m → ZMod q) where
  carrier := { x | ∀ t : Fin (rParam q m),
    x ⟨t.1 + kParam q m, by have := rParam_add_kParam hm; omega⟩ +
      ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j *
        x ⟨t.1 + j.1, by have := rParam_add_kParam hm; omega⟩ = 0 }
  zero_mem' := fun t ↦ by simp
  add_mem' := fun {x y} hx hy t ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    have hxt := hx t
    have hyt := hy t
    calc x ⟨t.1 + kParam q m, _⟩ + y ⟨t.1 + kParam q m, _⟩ +
          ((∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * x ⟨t.1 + j.1, _⟩) +
            ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * y ⟨t.1 + j.1, _⟩)
        = (x ⟨t.1 + kParam q m, _⟩ +
            ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * x ⟨t.1 + j.1, _⟩) +
          (y ⟨t.1 + kParam q m, _⟩ +
            ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * y ⟨t.1 + j.1, _⟩) := by ring
      _ = 0 + 0 := by rw [hxt, hyt]
      _ = 0 := add_zero 0
  smul_mem' := fun c {x} hx t ↦ by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
    have hxt := hx t
    calc c * x ⟨t.1 + kParam q m, _⟩ +
          ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * (c * x ⟨t.1 + j.1, _⟩)
        = c * x ⟨t.1 + kParam q m, _⟩ +
          c * ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * x ⟨t.1 + j.1, _⟩ := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c * (x ⟨t.1 + kParam q m, _⟩ +
          ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * x ⟨t.1 + j.1, _⟩) := by ring
      _ = c * 0 := by rw [hxt]
      _ = 0 := mul_zero c

/-- Membership characterization for `radiusOneCode`. -/
theorem mem_radiusOneCode_iff {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m) {x : Fin m → ZMod q} :
    x ∈ radiusOneCode q m hq hm ↔
      ∀ t : Fin (rParam q m),
        x ⟨t.1 + kParam q m, by have := rParam_add_kParam hm; omega⟩ +
          ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j *
            x ⟨t.1 + j.1, by have := rParam_add_kParam hm; omega⟩ = 0 := by
  rfl

/-- The $r \times m$ parity-check matrix $H$ over $\mathbb{Z}_q$ associated with `radiusOneCode`
(`eq:Hentries`). -/
noncomputable def radiusOneParityCheck (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Matrix (Fin (rParam q m)) (Fin m) (ZMod q) :=
  fun t i ↦
    if h1 : t.1 ≤ i.1 ∧ i.1 - t.1 < kParam q m then
      lfsrCoeffs q m hq hm ⟨i.1 - t.1, h1.2⟩
    else if i.1 = t.1 + kParam q m then 1
    else 0

/-- Matrix-vector multiplication by `radiusOneParityCheck` evaluates the $r$ parity checks. -/
theorem mulVec_radiusOneParityCheck (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (x : Fin m → ZMod q) (t : Fin (rParam q m)) :
    (radiusOneParityCheck q m hq hm *ᵥ x) t =
      x ⟨t.1 + kParam q m, by have := rParam_add_kParam hm; omega⟩ +
        ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j *
          x ⟨t.1 + j.1, by have := rParam_add_kParam hm; omega⟩ := by
  have hmk : rParam q m + kParam q m = m := rParam_add_kParam hm
  rw [Matrix.mulVec, dotProduct]
  let idxLast : Fin m := ⟨t.1 + kParam q m, by omega⟩
  have hidxLast : idxLast.1 = t.1 + kParam q m := rfl
  let fEmb : Fin (kParam q m) ↪ Fin m :=
    ⟨fun j ↦ ⟨t.1 + j.1, by omega⟩, fun j₁ j₂ h ↦ by
      have hv : t.1 + j₁.1 = t.1 + j₂.1 := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hfEmb : ∀ j : Fin (kParam q m), (fEmb j).1 = t.1 + j.1 := fun _ ↦ rfl
  let S : Finset (Fin m) := Finset.univ.map fEmb
  have hnotmem : idxLast ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    rw [hfEmb, hidxLast] at hv
    omega
  have hzero : ∀ i : Fin m, i ∉ insert idxLast S →
      radiusOneParityCheck q m hq hm t i * x i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, S, Finset.mem_map, Finset.mem_univ, true_and,
      not_or, not_exists] at hi
    obtain ⟨hne, hnotin⟩ := hi
    have h1 : ¬ (t.1 ≤ i.1 ∧ i.1 - t.1 < kParam q m) := by
      rintro ⟨hle, hlt⟩
      exact hnotin ⟨i.1 - t.1, hlt⟩ (Fin.ext (by rw [hfEmb]; dsimp; omega))
    have h2 : i.1 ≠ t.1 + kParam q m :=
      fun heq ↦ hne (Fin.ext (by rw [hidxLast]; exact heq))
    rw [radiusOneParityCheck, dite_eq_right h1, ite_eq_right h2, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (insert idxLast S)) fun i _ hi ↦ hzero i hi,
    Finset.sum_insert hnotmem, Finset.sum_map]
  congr 1
  · have h1 : ¬ (t.1 ≤ idxLast.1 ∧ idxLast.1 - t.1 < kParam q m) := by
      rw [hidxLast]; omega
    rw [radiusOneParityCheck, dite_eq_right h1, ite_eq_left hidxLast, one_mul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : t.1 ≤ (fEmb j).1 ∧ (fEmb j).1 - t.1 < kParam q m := by
      rw [hfEmb]; omega
    have hsub : (⟨(fEmb j).1 - t.1, h1.2⟩ : Fin (kParam q m)) = j :=
      Fin.ext (by dsimp; rw [hfEmb]; omega)
    rw [radiusOneParityCheck, dite_eq_left h1, hsub]
    rfl

/-- $\mathcal{C}_m = \ker H$. -/
theorem mem_radiusOneCode_iff_mulVec_eq_zero {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    {x : Fin m → ZMod q} :
    x ∈ radiusOneCode q m hq hm ↔ radiusOneParityCheck q m hq hm *ᵥ x = 0 := by
  rw [mem_radiusOneCode_iff, funext_iff]
  simp only [Pi.zero_apply, mulVec_radiusOneParityCheck]

end RadiusOneCodeDefs

/-! ### Proposition 2.2: cardinality and covering radius of `radiusOneCode` -/

section RadiusOneCodeProps

private noncomputable def extendSeq {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) (n : ℕ) : ZMod q :=
  if hn : n < kParam q m then u ⟨n, hn⟩
  else -∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j *
    extendSeq hq hm u (n - kParam q m + j.1)
termination_by n
decreasing_by omega

private lemma extendSeq_of_lt {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) {n : ℕ} (hn : n < kParam q m) :
    extendSeq hq hm u n = u ⟨n, hn⟩ := by
  rw [extendSeq, dite_eq_left hn]

private lemma extendSeq_add_kParam {q m : ℕ} (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (u : Fin (kParam q m) → ZMod q) (t : ℕ) :
    extendSeq hq hm u (t + kParam q m) =
      -∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * extendSeq hq hm u (t + j.1) := by
  rw [extendSeq]
  have hnot : ¬ (t + kParam q m < kParam q m) := by omega
  rw [dite_eq_right hnot]
  simp only [Nat.add_sub_cancel]

/-- Proposition 2.2 (Part 1, `prop:radius-one-code`): the code $\mathcal{C}_m$ has cardinality
$q^k$. -/
theorem card_radiusOneCode (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    Nat.card (radiusOneCode q m hq hm) = q ^ kParam q m := by
  have : NeZero q := ⟨by omega⟩
  have hmk : rParam q m + kParam q m = m := rParam_add_kParam hm
  let toPrefix : radiusOneCode q m hq hm → (Fin (kParam q m) → ZMod q) :=
    fun x j ↦ x.1 ⟨j.1, by omega⟩
  let fromPrefix : (Fin (kParam q m) → ZMod q) → radiusOneCode q m hq hm :=
    fun u ↦ ⟨fun i ↦ extendSeq hq hm u i.1, (mem_radiusOneCode_iff hq hm).mpr fun t ↦ by
      simp only [extendSeq_add_kParam]
      ring⟩
  have hbij : Function.Bijective toPrefix := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply Subtype.ext
      funext i
      have hcoord : ∀ n (hn : n < m), x.1 ⟨n, hn⟩ = y.1 ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          by_cases hlt : n < kParam q m
          · exact congrFun hxy ⟨n, hlt⟩
          · let t : Fin (rParam q m) := ⟨n - kParam q m, by omega⟩
            have hx := (mem_radiusOneCode_iff hq hm).mp x.2 t
            have hy := (mem_radiusOneCode_iff hq hm).mp y.2 t
            have hidx : (⟨t.1 + kParam q m, by omega⟩ : Fin m) = ⟨n, hn⟩ :=
              Fin.ext (by dsimp [t]; omega)
            rw [hidx] at hx hy
            have hsum :
                ∑ j : Fin (kParam q m),
                  lfsrCoeffs q m hq hm j * x.1 ⟨t.1 + j.1, by omega⟩ =
                ∑ j : Fin (kParam q m),
                  lfsrCoeffs q m hq hm j * y.1 ⟨t.1 + j.1, by omega⟩ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1
              exact ih (t.1 + j.1) (by dsimp [t]; omega) (by omega)
            have hadd : x.1 ⟨n, hn⟩ +
                ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * x.1 ⟨t.1 + j.1, by omega⟩ =
                y.1 ⟨n, hn⟩ +
                ∑ j : Fin (kParam q m), lfsrCoeffs q m hq hm j * x.1 ⟨t.1 + j.1, by omega⟩ := by
              rw [hx, hsum, hy]
            exact add_right_cancel hadd
      exact hcoord i.1 i.2
    · intro u
      refine ⟨fromPrefix u, funext fun j ↦ ?_⟩
      exact extendSeq_of_lt hq hm u j.2
  rw [Nat.card_congr (Equiv.ofBijective toPrefix hbij)]
  simp [ZMod.card]

/-- Every syndrome $\sigma \in \mathbb{Z}_q^r$ appears as a column of $H$
(`eq:all-syndromes-columns`). -/
theorem exists_col_radiusOneParityCheck_eq (q m : ℕ) (hq : 2 ≤ q) (hm : q + 1 ≤ m)
    (σ : Fin (rParam q m) → ZMod q) :
    ∃ i : Fin m, (fun t : Fin (rParam q m) ↦ radiusOneParityCheck q m hq hm t i) = σ := by
  have hr_pos : 1 ≤ rParam q m := rParam_pos hm
  have hfits : q ^ rParam q m + rParam q m - 2 ≤ kParam q m - 1 := coeff_fits hq hm
  have hmk : rParam q m + kParam q m = m := rParam_add_kParam hm
  have hqr_pos : 0 < q ^ rParam q m := Nat.pow_pos (by omega)
  have : NeZero (q ^ rParam q m) := ⟨Nat.ne_of_gt hqr_pos⟩
  let σ_rev : Fin (rParam q m) → ZMod q := fun j ↦ σ ⟨rParam q m - 1 - j.1, by omega⟩
  obtain ⟨s, hs⟩ := (chosenDeBruijn_bijective q m hq hm).2 σ_rev
  have hs_lt : s.val < q ^ rParam q m := s.val_lt
  have hi_lt : rParam q m - 1 + s.val < m := by omega
  refine ⟨⟨rParam q m - 1 + s.val, hi_lt⟩, funext fun t ↦ ?_⟩
  have h1 : t.1 ≤ rParam q m - 1 + s.val ∧ rParam q m - 1 + s.val - t.1 < kParam q m := by
    omega
  have hle_block : rParam q m - 1 + s.val - t.1 ≤ q ^ rParam q m + rParam q m - 2 := by
    omega
  rw [radiusOneParityCheck, dite_eq_left h1]
  rw [lfsrCoeffs_of_le q m hq hm _ hle_block]
  have harg : ((rParam q m - 1 + s.val - t.1 : ℕ) : ZMod (q ^ rParam q m)) =
      s + ((rParam q m - 1 - t.1 : ℕ) : ZMod (q ^ rParam q m)) := by
    have hnat : rParam q m - 1 + s.val - t.1 = s.val + (rParam q m - 1 - t.1) := by omega
    rw [hnat, Nat.cast_add, ZMod.natCast_zmod_val]
  rw [harg]
  have hev := congrFun hs ⟨rParam q m - 1 - t.1, by omega⟩
  dsimp [σ_rev] at hev
  rw [hev]
  congr 1
  apply Fin.ext
  dsimp
  omega

/-- Proposition 2.2 (Part 2, `prop:radius-one-code`): the code $\mathcal{C}_m$ has covering radius
at most $1$ in $\mathbb{Z}_q^m$. -/
theorem coveringRadius_radiusOneCode_le_one (q m : ℕ) [NeZero q] (hq : 2 ≤ q) (hm : q + 1 ≤ m) :
    TauCeti.coveringRadius (radiusOneCode q m hq hm : Set (Fin m → ZMod q)) ≤ 1 := by
  have hne : (radiusOneCode q m hq hm : Set (Fin m → ZMod q)).Nonempty :=
    ⟨0, (radiusOneCode q m hq hm).zero_mem⟩
  rw [TauCeti.coveringRadius_le_iff hne]
  intro y
  set σ : Fin (rParam q m) → ZMod q := radiusOneParityCheck q m hq hm *ᵥ y
  by_cases hσ : σ = 0
  · refine ⟨y, (mem_radiusOneCode_iff_mulVec_eq_zero hq hm).mpr hσ, ?_⟩
    rw [TauCeti.mem_hammingBall, hammingDist_self]
    exact Nat.zero_le 1
  · obtain ⟨i, hi⟩ := exists_col_radiusOneParityCheck_eq q m hq hm σ
    let y' : Fin m → ZMod q := y - Pi.single i 1
    have hy'_mem : y' ∈ radiusOneCode q m hq hm := by
      rw [mem_radiusOneCode_iff_mulVec_eq_zero hq hm]
      dsimp only [y']
      rw [Matrix.mulVec_sub]
      have hsingle : radiusOneParityCheck q m hq hm *ᵥ Pi.single i (1 : ZMod q) = σ := by
        rw [← hi]
        funext t
        rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsingle, sub_self]
    refine ⟨y', hy'_mem, TauCeti.mem_hammingBall.mpr ?_⟩
    have hdist : hammingDist y' y ≤ 1 := by
      rw [hammingDist]
      calc (Finset.univ.filter fun j : Fin m ↦ y' j ≠ y j).card
          ≤ ({i} : Finset (Fin m)).card := by
            refine Finset.card_le_card fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
            by_contra hji
            exact hj (by simp [y', Pi.single_eq_of_ne hji])
        _ = 1 := Finset.card_singleton i
    exact hdist

end RadiusOneCodeProps

end Papers.arxiv_2606_29236

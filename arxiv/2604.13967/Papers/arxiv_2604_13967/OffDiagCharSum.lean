module

public import Papers.arxiv_2604_13967.OffDiagNormTrace

/-!
# Joint Off-Diagonal Character-Sum Evaluations over $\mathbb{F}_{q^2}$

This module evaluates the joint off-diagonal character sum
$\sum_{\xi \in \Xi} \psi_q(v_1(\xi) + v_2(\xi)) = -q \tau_m \mp 1$ and combines the norm-trace
reduction from `Papers.arxiv_2604_13967.OffDiagNormTrace` to obtain the main off-diagonal
character-sum evaluations over $F = \mathbb{F}_{q^2}$ for Lemma 4 of Haode Yan
and Kangquan Li, *A class of locally differentially $4$-uniform power functions with Niho
exponents* (`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.sum_v1Pair_add_v2Pair_of_even`,
  `Papers.arxiv_2604_13967.sum_v1Pair_add_v2Pair_of_odd`: joint character-sum evaluations over
  $\mathbb{F}_q$.
- `Papers.arxiv_2604_13967.sum_offDiagXiFinset_v1Xi_of_odd`: odd-$m$ single-invariant evaluation
  $\sum_{\xi \in \Xi} \psi_q(v_1(\xi)) = q - 2$.
- `Papers.arxiv_2604_13967.sum_offDiagXiFinset_v1Xi_add_v2Xi_of_even`,
  `Papers.arxiv_2604_13967.sum_offDiagXiFinset_v1Xi_add_v2Xi_of_odd`: joint character-sum
  evaluations $\sum_{\xi \in \Xi} \psi_q(v_1(\xi) + v_2(\xi)) = -q \tau_m \mp 1$.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 456–482): off-diagonal
  $\xi$-parameterization and evaluation of $n_4$ in Lemma 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open Finset

/-! ### Section 4: Evaluation of $\sum_{\xi \in \Xi} \psi_q(v_1(\xi) + v_2(\xi))$ -/

section JointV1V2Sum

variable {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q] [CharP E_q 2]

omit [CharP E_q 2] in
private lemma mem_erase_zero_one_iff {x : E_q} :
    x ∈ (Finset.univ.erase (0 : E_q)).erase 1 ↔ x ≠ 1 ∧ x ≠ 0 := by
  rw [Finset.mem_erase, Finset.mem_erase, and_iff_left (Finset.mem_univ _)]

omit [Fintype E_q] [DecidableEq E_q] in
/-- For $x \in E_q \setminus \{0, 1\}$, $v_2(0, x^2) = (x^{-1})^2$. -/
lemma v2Pair_zero_sq {x : E_q} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    v2Pair ((0 : E_q), x ^ 2) = (x⁻¹) ^ 2 := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
  have hsq1 : x ^ 2 + 1 ≠ 0 := by
    rw [show x ^ 2 + 1 = (x + 1) ^ 2 by rw [add_sq_charTwo, one_pow]]; exact pow_ne_zero 2 hx1'
  rw [v2Pair_def]; dsimp only; rw [add_zero, zero_pow (by decide), add_zero, inv_pow, sq (x ^ 2),
    mul_comm (x ^ 2) (x ^ 2 + 1), ← mul_assoc, div_mul_eq_div_div,
    div_self (mul_ne_zero hsq1 (pow_ne_zero 2 hx0)), one_div]

/-- Piece 1 ($T = 0$): summing $\psi_q(v_1(0, x^2) + v_2(0, x^2))$ over
$x \in E_q \setminus \{0, 1\}$ gives $\mathcal{K}(1) - 1$. -/
lemma sum_erase_zero_one_v1Pair_add_v2Pair_zero : ∑ x ∈ (Finset.univ.erase (0 : E_q)).erase 1,
      stdAddChar₂ E_q (v1Pair (0, x ^ 2) + v2Pair (0, x ^ 2)) = kloostermanEq E_q 1 - 1 := by
  have h1 : (1 : E_q) ∈ Finset.univ.erase (0 : E_q) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have hk := Finset.add_sum_erase (Finset.univ.erase (0 : E_q))
    (fun u : E_q ↦ stdAddChar₂ E_q (u + 1 * u⁻¹)) h1
  rw [← kloostermanEq_def, one_mul, inv_one, CharTwo.add_self_eq_zero, stdAddChar₂_zero] at hk
  refine Eq.trans (Finset.sum_bij (fun x _ ↦ (x + 1) / x) ?_ ?_ ?_ ?_) (by linear_combination hk)
  · intro x hx; rcases mem_erase_zero_one_iff.mp hx with ⟨hx1, hx0⟩
    exact mem_erase_zero_one_iff.mpr
      ⟨fun h ↦ one_ne_zero (add_left_cancel (a := x)
        (((div_eq_one_iff_eq hx0).mp h).trans (add_zero x).symm)),
       div_ne_zero (fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)) hx0⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h0₁ : x₁ ≠ 0 := (mem_erase_zero_one_iff.mp hx₁).2
    have h0₂ : x₂ ≠ 0 := (mem_erase_zero_one_iff.mp hx₂).2
    have h1 : 1 + x₁⁻¹ = 1 + x₂⁻¹ := by
      calc 1 + x₁⁻¹ = (x₁ + 1) / x₁ := by rw [add_div, div_self h0₁, one_div]
        _ = 1 + x₂⁻¹ := by rw [h, add_div, div_self h0₂, one_div]
    exact inv_injective (add_left_cancel h1)
  · intro u hu; rcases mem_erase_zero_one_iff.mp hu with ⟨hu1, hu0⟩
    have hu1' : u + 1 ≠ 0 := fun h ↦ hu1 (CharTwo.add_eq_zero.mp h)
    refine ⟨(u + 1)⁻¹, mem_erase_zero_one_iff.mpr
      ⟨fun h ↦ hu0 (add_right_cancel ((inv_eq_one.mp h).trans (zero_add 1).symm)),
       inv_ne_zero hu1'⟩, ?_⟩
    calc ((u + 1)⁻¹ + 1) / (u + 1)⁻¹ = ((u + 1)⁻¹ + 1) * (u + 1) := div_inv_eq_mul _ _
      _ = (u + 1)⁻¹ * (u + 1) + (u + 1) := by ring
      _ = u + (1 + 1) := by rw [inv_mul_cancel₀ hu1']; ring
      _ = u := by rw [CharTwo.add_self_eq_zero, add_zero]
  · intro x hx; rcases mem_erase_zero_one_iff.mp hx with ⟨hx1, hx0⟩
    have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
    rw [v1Pair_zero_sq hx0 hx1, v2Pair_zero_sq hx0 hx1, ← add_sq_charTwo, stdAddChar₂_sq]
    congr 1; rw [one_mul, inv_div]; apply mul_right_cancel₀ (mul_ne_zero hx0 hx1')
    calc ((x + 1)⁻¹ + x⁻¹) * (x * (x + 1))
        = ((x + 1)⁻¹ * (x + 1)) * x + (x⁻¹ * x) * (x + 1) := by ring
      _ = (x + x) + 1 := by rw [inv_mul_cancel₀ hx1', inv_mul_cancel₀ hx0]; ring
      _ = (x ^ 2 + x ^ 2) + 1 := by
        rw [CharTwo.add_self_eq_zero x, CharTwo.add_self_eq_zero (x ^ 2)]
      _ = (x + 1) ^ 2 + x ^ 2 := by rw [add_sq_charTwo, one_pow]; ring
      _ = ((x + 1) / x * x) * (x + 1) + (x / (x + 1) * (x + 1)) * x := by
        rw [div_mul_cancel₀ _ hx0, div_mul_cancel₀ _ hx1']; ring
      _ = ((x + 1) / x + x / (x + 1)) * (x * (x + 1)) := by ring

/-- Piece 2 ($T = 1$): summing $2 \psi_q(v_1(p) + v_2(p))$ over `p ∈ offDiagPairs E_q` with
`p.1 = 1` gives $q - 1 + \psi_q(1)$. -/
lemma sum_offDiagPairs_filter_fst_eq_one {q : ℕ} (hcard_q : Fintype.card E_q = q) :
    ∑ p ∈ (offDiagPairs E_q).filter (fun p ↦ p.1 = 1), 2 * stdAddChar₂ E_q (v1Pair p + v2Pair p) =
      (q : ℂ) - 1 + stdAddChar₂ E_q 1 := by
  have h1 : (∑ p ∈ (offDiagPairs E_q).filter (fun p ↦ p.1 = 1),
        2 * stdAddChar₂ E_q (v1Pair p + v2Pair p)) =
      ∑ n ∈ (Finset.univ.erase (1 : E_q)).filter (fun n : E_q ↦ stdAddChar₂ E_q n = -1),
        2 * (1 : ℂ) := by
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_
      (fun p₁ hp₁ p₂ hp₂ h ↦
        Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h) ?_ ?_
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp1⟩
      rcases mem_offDiagPairs_iff.mp hp_mem with ⟨_, hp2_1, _, hp_ψ⟩
      rw [hp1, one_pow, div_one] at hp_ψ
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2_1, Finset.mem_univ _⟩, hp_ψ⟩
    · intro n hn; rcases Finset.mem_filter.mp hn with ⟨hn_er, hn_ψ⟩
      have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn_er).1
      refine ⟨(1, n), Finset.mem_filter.mpr
        ⟨mem_offDiagPairs_iff.mpr ⟨one_ne_zero, hn1, hn1, ?_⟩, rfl⟩, rfl⟩
      rw [one_pow, div_one, hn_ψ]
    · intro p hp
      have hp1 : p.1 = 1 := (Finset.mem_filter.mp hp).2
      have hv_eq : v2Pair p = v1Pair p := by
        rw [v1Pair_def, v2Pair_def]; rw [hp1, add_assoc p.2 1 1, CharTwo.add_self_eq_zero, add_zero]
      rw [hv_eq, CharTwo.add_self_eq_zero, stdAddChar₂_zero]
  have hcard1 : 1 ≤ q := hcard_q ▸ Fintype.card_pos
  have hsum_er1 : ∑ n ∈ Finset.univ.erase (1 : E_q), stdAddChar₂ E_q n = -stdAddChar₂ E_q 1 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset E_q)
      (fun n : E_q ↦ stdAddChar₂ E_q n) (Finset.mem_univ 1)
    rw [sum_stdAddChar₂] at h; linear_combination h
  rw [h1, sum_filter_stdAddChar₂_eq_neg_one (Finset.univ.erase (1 : E_q)) (fun n ↦ n) (fun _ ↦ 1)]
  simp only [mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 1),
    Finset.card_univ, hcard_q, nsmul_eq_mul, Nat.cast_sub hcard1, Nat.cast_one, mul_one, hsum_er1]
  ring

variable (E_q) in
/-- Parameter finset $\{(r, y) \in E_q \times E_q : \psi_q(r^{-1}) = -1 \land y \notin \{0, 1\}
\land (y^2 + y)(r + 1)^2 + r \ne 0\}$ for Piece 3 ($T \notin \{0, 1\}$) of the $v_1 + v_2$ sum. -/
noncomputable def v12ParamPairs : Finset (E_q × E_q) :=
  Finset.univ.filter fun q : E_q × E_q ↦
    stdAddChar₂ E_q q.1⁻¹ = -1 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ (q.2 ^ 2 + q.2) * (q.1 + 1) ^ 2 + q.1 ≠ 0

omit [Fintype E_q] [DecidableEq E_q] [CharP E_q 2] in
/-- Rational parameterization $(r, y) \mapsto (T, N_1) = (u r / (u r + 1), y^2 / (u r + 1))$ where
$u = y^2 + y$. -/
def v12ParamMap (q : E_q × E_q) : E_q × E_q :=
  (((q.2 ^ 2 + q.2) * q.1) / ((q.2 ^ 2 + q.2) * q.1 + 1), q.2 ^ 2 / ((q.2 ^ 2 + q.2) * q.1 + 1))

omit [Fintype E_q] [DecidableEq E_q] in
private lemma sq_add_self_ne_zero {y : E_q} (hy0 : y ≠ 0) (hy1 : y ≠ 1) : y ^ 2 + y ≠ 0 := by
  rw [show y ^ 2 + y = y * (y + 1) by ring]
  exact mul_ne_zero hy0 (fun h ↦ hy1 (CharTwo.add_eq_zero.mp h))

omit [Fintype E_q] [DecidableEq E_q] in
private lemma ne_zero_of_stdAddChar₂_inv {r : E_q}
    (hr_ψ : stdAddChar₂ E_q r⁻¹ = -1) : r ≠ 0 :=
  fun h0 ↦ by rw [h0, inv_zero, stdAddChar₂_zero] at hr_ψ; norm_num at hr_ψ

omit [Fintype E_q] [DecidableEq E_q] in
private lemma mul_add_one_ne_zero_of_stdAddChar₂_inv [Finite E_q] {r y : E_q}
    (hr_ψ : stdAddChar₂ E_q r⁻¹ = -1) : (y ^ 2 + y) * r + 1 ≠ 0 := fun h0 ↦ by
  have hr0 : r ≠ 0 := ne_zero_of_stdAddChar₂_inv hr_ψ
  have hru : r⁻¹ = y ^ 2 + y := mul_left_cancel₀ hr0
    ((mul_inv_cancel₀ hr0).trans ((CharTwo.add_eq_zero.mp h0).symm.trans (mul_comm _ _)))
  have hψ1 : stdAddChar₂ E_q r⁻¹ = 1 := hru ▸ stdAddChar₂_sq_add_self y
  rw [hr_ψ] at hψ1; norm_num at hψ1

omit [Fintype E_q] [DecidableEq E_q] in
private lemma div_add_one_add_one {x : E_q} (hx : x + 1 ≠ 0) : x / (x + 1) + 1 = (x + 1)⁻¹ := by
  rw [div_add_one hx, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, one_div]

omit [Fintype E_q] [DecidableEq E_q] in
private lemma prod_denom_v12Param (r y : E_q) :
    ((y ^ 2 + y) * r + y ^ 2 + 1) * ((y ^ 2 + y) * r + y ^ 2) =
      (y ^ 2 + y) * ((y ^ 2 + y) * (r + 1) ^ 2 + r) := by
  have hu2 : y ^ 4 + y ^ 2 = (y ^ 2 + y) ^ 2 := by
    calc y ^ 4 + y ^ 2 = (y ^ 2) ^ 2 + y ^ 2 := by ring
      _ = (y ^ 2 + y) ^ 2 := (add_sq_charTwo (y ^ 2) y).symm
  have hr2 : (r + 1) ^ 2 = r ^ 2 + 1 := by rw [add_sq_charTwo, one_pow]
  calc ((y ^ 2 + y) * r + y ^ 2 + 1) * ((y ^ 2 + y) * r + y ^ 2)
      = (y ^ 2 + y) ^ 2 * r ^ 2 + (y ^ 2 + y) * r * (y ^ 2 + y ^ 2) +
          (y ^ 2 + y) * r + (y ^ 4 + y ^ 2) := by ring
    _ = (y ^ 2 + y) * ((y ^ 2 + y) * (r + 1) ^ 2 + r) := by
      rw [CharTwo.add_self_eq_zero, mul_zero, add_zero, hu2, hr2]; ring

omit [Fintype E_q] [DecidableEq E_q] in
private lemma norm_div_trace_sq_v12Param {r y : E_q} (hr0 : r ≠ 0) (hu0 : y ^ 2 + y ≠ 0)
    (hw0 : (y ^ 2 + y) * r + 1 ≠ 0) :
    (y ^ 2 / ((y ^ 2 + y) * r + 1)) / (((y ^ 2 + y) * r) / ((y ^ 2 + y) * r + 1)) ^ 2 =
      r⁻¹ + ((y / ((y ^ 2 + y) * r)) ^ 2 + y / ((y ^ 2 + y) * r)) := by
  let u := y ^ 2 + y; let w := u * r + 1; have hur0 : u * r ≠ 0 := mul_ne_zero hu0 hr0
  have hT0 : u * r / w ≠ 0 := div_ne_zero hur0 hw0
  change (y ^ 2 / w) / (u * r / w) ^ 2 = r⁻¹ + ((y / (u * r)) ^ 2 + y / (u * r))
  rw [div_eq_iff (pow_ne_zero 2 hT0)]
  have hy2_u : y ^ 2 = u + y := by dsimp [u]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc y ^ 2 / w = (y ^ 2 * w) / w ^ 2 := by rw [sq w, mul_div_mul_right _ _ hw0]
    _ = ((u + y) * (u * r) + y ^ 2) / w ^ 2 := by dsimp [w]; rw [hy2_u]; ring
    _ = ((r⁻¹ * r) * u ^ 2 * r + y ^ 2 + y * (u * r)) / w ^ 2 := by rw [inv_mul_cancel₀ hr0]; ring
    _ = (r⁻¹ * (u * r) ^ 2 + (y / (u * r) * (u * r)) ^ 2 +
          (y / (u * r) * (u * r)) * (u * r)) / w ^ 2 := by rw [div_mul_cancel₀ _ hur0]; ring
    _ = (r⁻¹ + ((y / (u * r)) ^ 2 + y / (u * r))) * ((u * r) ^ 2 / w ^ 2) := by
        rw [mul_div_assoc']; ring
    _ = (r⁻¹ + ((y / (u * r)) ^ 2 + y / (u * r))) * (u * r / w) ^ 2 := by rw [div_pow (u * r) w]

omit [Fintype E_q] [DecidableEq E_q] in
/-- Exact Artin–Schreier reduction of $v_1 + v_2$ under `v12ParamMap`: for
$s = (y^2 + y)(r + 1)^2 + r \ne 0$ and $t = (r + 1)^2 / s$,
$v_1(\mathrm{v12ParamMap}(r, y)) + v_2(\mathrm{v12ParamMap}(r, y)) = (r + 1) t + (t^2 + t)$. -/
lemma v1Pair_add_v2Pair_v12ParamMap {r y : E_q}
    (hw0 : (y ^ 2 + y) * r + 1 ≠ 0) (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hs0 : (y ^ 2 + y) * (r + 1) ^ 2 + r ≠ 0) :
    v1Pair (v12ParamMap (r, y)) + v2Pair (v12ParamMap (r, y)) =
      (r + 1) ^ 3 / ((y ^ 2 + y) * (r + 1) ^ 2 + r) +
        (((r + 1) ^ 2 / ((y ^ 2 + y) * (r + 1) ^ 2 + r)) ^ 2 +
          (r + 1) ^ 2 / ((y ^ 2 + y) * (r + 1) ^ 2 + r)) := by
  let u : E_q := y ^ 2 + y; let w : E_q := u * r + 1; let s : E_q := u * (r + 1) ^ 2 + r
  have hy1' : y + 1 ≠ 0 := fun h ↦ hy1 (CharTwo.add_eq_zero.mp h)
  have hu0 : u ≠ 0 := sq_add_self_ne_zero hy0 hy1
  have hu2 : y ^ 4 + y ^ 2 = u ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ← add_sq_charTwo]
  have hr2 : (r + 1) ^ 2 = r ^ 2 + 1 := by rw [add_sq_charTwo, one_pow]
  have hprod12 : (u * r + y ^ 2 + 1) * (u * r + y ^ 2) = u * s := prod_denom_v12Param r y
  have hprod_ne : (u * r + y ^ 2 + 1) * (u * r + y ^ 2) ≠ 0 := hprod12.symm ▸ mul_ne_zero hu0 hs0
  let T : E_q := u * r / w; let N₁ : E_q := y ^ 2 / w
  have hwT : w * T = u * r := mul_div_cancel₀ (u * r) hw0
  have hwN1 : w * N₁ = y ^ 2 := mul_div_cancel₀ (y ^ 2) hw0
  have hwN2 : w * (N₁ + T + 1) = y ^ 2 + 1 := by
    calc w * (N₁ + T + 1) = w * N₁ + w * T + w := by ring
      _ = y ^ 2 + (u * r + u * r) + 1 := by rw [hwN1, hwT]; dsimp [w]; ring
      _ = y ^ 2 + 1 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hwN1_1 : w * (N₁ + 1) = u * r + y ^ 2 + 1 := by rw [mul_add, mul_one, hwN1]; dsimp [w]; ring
  have hwN2_1 : w * (N₁ + T) = u * r + y ^ 2 := by rw [mul_add, hwN1, hwT]; ring
  have hnum_w3 : w ^ 3 * (N₁ * (N₁ + T + 1) + T ^ 3) = u ^ 2 * (u * r * (r + 1) ^ 2 + 1) := by
    calc w ^ 3 * (N₁ * (N₁ + T + 1) + T ^ 3)
        = w * (w * N₁) * (w * (N₁ + T + 1)) + (w * T) ^ 3 := by ring
      _ = (u * r + 1) * (y ^ 4 + y ^ 2) + u ^ 3 * r ^ 3 := by rw [hwN1, hwN2, hwT]; dsimp [w]; ring
      _ = u ^ 2 * (u * r * (r + 1) ^ 2 + 1) := by rw [hu2, hr2]; ring
  have hden1_w3 : w ^ 3 * (N₁ * (N₁ + 1) ^ 2) = y ^ 2 * (u * r + y ^ 2 + 1) ^ 2 := by
    rw [← hwN1_1, ← hwN1]; ring
  have hden2_w3 : w ^ 3 * ((N₁ + T + 1) * (N₁ + T) ^ 2) = (y ^ 2 + 1) * (u * r + y ^ 2) ^ 2 := by
    rw [← hwN2_1, ← hwN2]; ring
  have hy2_1_ne : y ^ 2 + 1 ≠ 0 := by
    rw [show y ^ 2 + 1 = (y + 1) ^ 2 by rw [add_sq_charTwo, one_pow]]; exact pow_ne_zero 2 hy1'
  have hD1_ne : y ^ 2 * (u * r + y ^ 2 + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hy0) (pow_ne_zero 2 (left_ne_zero_of_mul hprod_ne))
  have hD2_ne : (y ^ 2 + 1) * (u * r + y ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero hy2_1_ne (pow_ne_zero 2 (right_ne_zero_of_mul hprod_ne))
  have hv1_eq : v1Pair (v12ParamMap (r, y)) =
      (u ^ 2 * (u * r * (r + 1) ^ 2 + 1)) / (y ^ 2 * (u * r + y ^ 2 + 1) ^ 2) := by
    rw [v1Pair_def]
    change (N₁ * (N₁ + T + 1) + T ^ 3) / (N₁ * (N₁ + 1) ^ 2) = _
    rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hw0), hnum_w3, hden1_w3]
  have hv2_eq : v2Pair (v12ParamMap (r, y)) =
      (u ^ 2 * (u * r * (r + 1) ^ 2 + 1)) / ((y ^ 2 + 1) * (u * r + y ^ 2) ^ 2) := by
    rw [v2Pair_def]
    change (N₁ * (N₁ + T + 1) + T ^ 3) / ((N₁ + T + 1) * (N₁ + T) ^ 2) = _
    rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hw0), hnum_w3, hden2_w3]
  rw [hv1_eq, hv2_eq, div_add_div _ _ hD1_ne hD2_ne]
  have hD_sum : y ^ 2 * (u * r + y ^ 2 + 1) ^ 2 + (y ^ 2 + 1) * (u * r + y ^ 2) ^ 2 =
      u ^ 2 * (r + 1) ^ 2 := by
    have hsq1 : (u * r + y ^ 2 + 1) ^ 2 = (u * r) ^ 2 + y ^ 4 + 1 := by
      rw [add_sq_charTwo, add_sq_charTwo, one_pow]; ring
    have hsq2 : (u * r + y ^ 2) ^ 2 = (u * r) ^ 2 + y ^ 4 := by rw [add_sq_charTwo]; ring
    rw [hsq1, hsq2]
    calc y ^ 2 * ((u * r) ^ 2 + y ^ 4 + 1) + (y ^ 2 + 1) * ((u * r) ^ 2 + y ^ 4)
        = (y ^ 2 + y ^ 2) * ((u * r) ^ 2 + y ^ 4) + u ^ 2 * r ^ 2 + (y ^ 4 + y ^ 2) := by ring
      _ = u ^ 2 * (r + 1) ^ 2 := by
        rw [CharTwo.add_self_eq_zero, zero_mul, zero_add, hu2, hr2]; ring
  have hD_prod : (y ^ 2 * (u * r + y ^ 2 + 1) ^ 2) * ((y ^ 2 + 1) * (u * r + y ^ 2) ^ 2) =
      u ^ 4 * s ^ 2 := by
    rw [show (y ^ 2 * (u * r + y ^ 2 + 1) ^ 2) * ((y ^ 2 + 1) * (u * r + y ^ 2) ^ 2) =
      (y ^ 4 + y ^ 2) * ((u * r + y ^ 2 + 1) * (u * r + y ^ 2)) ^ 2 by ring, hu2, hprod12]; ring
  have hnum_comb : u ^ 2 * (u * r * (r + 1) ^ 2 + 1) * ((y ^ 2 + 1) * (u * r + y ^ 2) ^ 2) +
        y ^ 2 * (u * r + y ^ 2 + 1) ^ 2 * (u ^ 2 * (u * r * (r + 1) ^ 2 + 1)) =
      u ^ 4 * ((r + 1) ^ 2 * (u * r * (r + 1) ^ 2 + 1)) := by
    rw [mul_comm (y ^ 2 * _), ← mul_add, add_comm ((y ^ 2 + 1) * _), hD_sum]; ring
  rw [hnum_comb, hD_prod, mul_div_mul_left _ _ (pow_ne_zero 4 hu0)]
  change (r + 1) ^ 2 * (u * r * (r + 1) ^ 2 + 1) / s ^ 2 =
    (r + 1) ^ 3 / s + (((r + 1) ^ 2 / s) ^ 2 + (r + 1) ^ 2 / s)
  rw [div_eq_iff (pow_ne_zero 2 hs0)]
  have hs_div : (r + 1) ^ 3 / s * s ^ 2 = (r + 1) ^ 3 * s := by
    rw [sq s, ← mul_assoc, div_mul_cancel₀ _ hs0]
  have hs_div2 : (r + 1) ^ 2 / s * s ^ 2 = (r + 1) ^ 2 * s := by
    rw [sq s, ← mul_assoc, div_mul_cancel₀ _ hs0]
  have hs_div3 : ((r + 1) ^ 2 / s) ^ 2 * s ^ 2 = (r + 1) ^ 4 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs0)]; ring
  have hs_mul : u * r * (r + 1) ^ 2 + 1 = r * s + (r + 1) ^ 2 := by
    dsimp [s]; rw [hr2, ← sub_zero (r * _ + _), ← CharTwo.add_self_eq_zero (r ^ 2)]; ring
  have hr_add : (r + 1) + 1 = r := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  calc (r + 1) ^ 2 * (u * r * (r + 1) ^ 2 + 1)
      = (r + 1) ^ 2 * (((r + 1) + 1) * s + (r + 1) ^ 2) := by rw [hs_mul, hr_add]
    _ = (r + 1) ^ 3 * s + ((r + 1) ^ 4 + (r + 1) ^ 2 * s) := by ring
    _ = ((r + 1) ^ 3 / s + (((r + 1) ^ 2 / s) ^ 2 + (r + 1) ^ 2 / s)) * s ^ 2 := by
        rw [add_mul, add_mul, hs_div, hs_div3, hs_div2]

/-- Bijection between `v12ParamPairs E_q` and `(offDiagPairs E_q).filter (fun p ↦ ¬p.1 = 1)`
via `v12ParamMap`. -/
lemma sum_offDiagPairs_filter_fst_ne_one_eq_sum_v12ParamPairs (f : E_q × E_q → ℂ) :
    ∑ p ∈ (offDiagPairs E_q).filter (fun p ↦ ¬p.1 = 1), f p =
      ∑ q ∈ v12ParamPairs E_q, f (v12ParamMap q) := by
  symm
  refine Finset.sum_bij (fun q _ ↦ v12ParamMap q) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨hr_ψ, hy0, hy1, hs0⟩
    let u : E_q := q.2 ^ 2 + q.2; let w : E_q := u * q.1 + 1
    have hu0 : u ≠ 0 := sq_add_self_ne_zero hy0 hy1
    have hr0 : q.1 ≠ 0 := ne_zero_of_stdAddChar₂_inv hr_ψ
    have hw0 : w ≠ 0 := mul_add_one_ne_zero_of_stdAddChar₂_inv hr_ψ
    have hprod_ne : (u * q.1 + q.2 ^ 2 + 1) * (u * q.1 + q.2 ^ 2) ≠ 0 :=
      (prod_denom_v12Param q.1 q.2).symm ▸ mul_ne_zero hu0 hs0
    refine Finset.mem_filter.mpr
      ⟨mem_offDiagPairs_iff.mpr ⟨div_ne_zero (mul_ne_zero hu0 hr0) hw0, ?_, ?_, ?_⟩,
       ?_⟩
    · intro (h : q.2 ^ 2 / w = 1)
      exact left_ne_zero_of_mul hprod_ne (by rw [show u * q.1 + q.2 ^ 2 + 1 = q.2 ^ 2 + w
        by dsimp [w]; ring, (div_eq_one_iff_eq hw0).mp h, CharTwo.add_self_eq_zero])
    · intro (h : q.2 ^ 2 / w = u * q.1 / w)
      exact right_ne_zero_of_mul hprod_ne
        (by rw [((div_left_inj₀ hw0).mp h).symm, CharTwo.add_self_eq_zero])
    · change stdAddChar₂ E_q ((q.2 ^ 2 / w) / (u * q.1 / w) ^ 2) = -1
      rw [norm_div_trace_sq_v12Param hr0 hu0 hw0, stdAddChar₂_add, stdAddChar₂_sq_add_self,
        mul_one, hr_ψ]
    · intro (h : u * q.1 / w = 1)
      exact one_ne_zero (add_left_cancel (a := u * q.1)
        (((div_eq_one_iff_eq hw0).mp h).symm.trans (add_zero _).symm))
  · intro q₁ hq₁ q₂ hq₂ h; rcases (Finset.mem_filter.mp hq₁).2 with ⟨hr₁_ψ, hy₁0, hy₁1, _⟩
    rcases (Finset.mem_filter.mp hq₂).2 with ⟨hr₂_ψ, hy₂0, hy₂1, _⟩
    let u₁ : E_q := q₁.2 ^ 2 + q₁.2; let u₂ : E_q := q₂.2 ^ 2 + q₂.2
    have hT_eq : u₁ * q₁.1 / (u₁ * q₁.1 + 1) = u₂ * q₂.1 / (u₂ * q₂.1 + 1) := congrArg Prod.fst h
    have hN_eq : q₁.2 ^ 2 / (u₁ * q₁.1 + 1) = q₂.2 ^ 2 / (u₂ * q₂.1 + 1) := congrArg Prod.snd h
    have hw₁0 : u₁ * q₁.1 + 1 ≠ 0 := mul_add_one_ne_zero_of_stdAddChar₂_inv hr₁_ψ
    have hw₂0 : u₂ * q₂.1 + 1 ≠ 0 := mul_add_one_ne_zero_of_stdAddChar₂_inv hr₂_ψ
    have hw_eq : u₁ * q₁.1 + 1 = u₂ * q₂.1 + 1 := inv_injective (by
      rw [← div_add_one_add_one hw₁0, ← div_add_one_add_one hw₂0, hT_eq])
    have hy_eq : q₁.2 = q₂.2 :=
      sq_bijective.injective ((div_left_inj₀ hw₁0).mp (by rw [← hw_eq] at hN_eq; exact hN_eq))
    have hu_eq : u₁ = u₂ := by dsimp [u₁, u₂]; rw [hy_eq]
    have hr_eq : q₁.1 = q₂.1 := mul_left_cancel₀ (sq_add_self_ne_zero hy₂0 hy₂1)
      (by have hur := add_right_cancel hw_eq; rw [hu_eq] at hur; exact hur)
    exact Prod.ext hr_eq hy_eq
  · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_mem, hT1⟩
    rcases mem_offDiagPairs_iff.mp hp_mem with ⟨hT0, hN1_1, hNT, hψ⟩
    have hT1' : p.1 + 1 ≠ 0 := fun h ↦ hT1 (CharTwo.add_eq_zero.mp h)
    rcases sq_bijective.surjective (p.2 / (p.1 + 1)) with ⟨y, hy⟩; dsimp only at hy
    have hy0 : y ≠ 0 := by
      rintro rfl; rw [zero_pow (by decide)] at hy
      rw [(div_eq_zero_iff.mp hy.symm).resolve_right hT1', zero_div, stdAddChar₂_zero] at hψ
      norm_num at hψ
    have hy1 : y ≠ 1 := by
      rintro rfl; rw [one_pow] at hy
      have hrat : p.2 / p.1 ^ 2 = (p.1⁻¹) ^ 2 + p.1⁻¹ := by
        rw [(div_eq_one_iff_eq hT1').mp hy.symm, add_div, sq, div_mul_eq_div_div, div_self hT0,
          one_div, one_div, inv_pow, ← sq, add_comm]
      have hψ1 : stdAddChar₂ E_q (p.2 / p.1 ^ 2) = 1 := hrat ▸ stdAddChar₂_sq_add_self p.1⁻¹
      rw [hψ] at hψ1; norm_num at hψ1
    let u : E_q := y ^ 2 + y; have hu0 : u ≠ 0 := sq_add_self_ne_zero hy0 hy1
    let r : E_q := p.1 / ((p.1 + 1) * u); have hr0 : r ≠ 0 := div_ne_zero hT0 (mul_ne_zero hT1' hu0)
    have hur : u * r = p.1 / (p.1 + 1) := by
      dsimp [r]; rw [mul_div_assoc', mul_comm u, mul_div_mul_right _ _ hu0]
    have hw : u * r + 1 = (p.1 + 1)⁻¹ := by rw [hur, div_add_one_add_one hT1']
    have hmap : v12ParamMap (r, y) = p := by
      dsimp [v12ParamMap]; change (u * r / (u * r + 1), y ^ 2 / (u * r + 1)) = p
      rw [hw, hur, hy, div_inv_eq_mul, div_mul_cancel₀ _ hT1', div_inv_eq_mul,
        div_mul_cancel₀ _ hT1']
    refine ⟨(r, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hy0, hy1, ?_⟩, hmap⟩
    · have hw0 : u * r + 1 ≠ 0 := hw.symm ▸ inv_ne_zero hT1'
      have hp_div : p.2 / p.1 ^ 2 = (y ^ 2 / (u * r + 1)) / ((u * r) / (u * r + 1)) ^ 2 := by
        rw [← congrArg Prod.fst hmap, ← congrArg Prod.snd hmap]; rfl
      have hψ_eq := hψ
      rw [hp_div, norm_div_trace_sq_v12Param hr0 hu0 hw0, stdAddChar₂_add,
        stdAddChar₂_sq_add_self, mul_one] at hψ_eq; exact hψ_eq
    · intro (hs0 : u * (r + 1) ^ 2 + r = 0)
      have hprod0 : (u * r + y ^ 2 + 1) * (u * r + y ^ 2) = 0 := by
        rw [prod_denom_v12Param r y, hs0, mul_zero]
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · apply hN1_1; rw [← congrArg Prod.snd hmap]; change y ^ 2 / (u * r + 1) = 1
        rw [CharTwo.add_eq_zero.mp (by linear_combination h1 : y ^ 2 + (u * r + 1) = 0),
          div_self (hw.symm ▸ inv_ne_zero hT1')]
      · apply hNT; rw [← congrArg Prod.fst hmap, ← congrArg Prod.snd hmap]
        change y ^ 2 / (u * r + 1) = u * r / (u * r + 1)
        rw [CharTwo.add_eq_zero.mp (by linear_combination h2 : y ^ 2 + u * r = 0)]

omit [Fintype E_q] [DecidableEq E_q] in
private lemma one_add_inv_add_one_inv {x : E_q} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    1 + ((x + 1)⁻¹ + 1)⁻¹ = x⁻¹ := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
  have h1 : (x + 1)⁻¹ + 1 = x / (x + 1) := by
    rw [inv_eq_one_div, div_add_one hx1', add_comm 1 (x + 1), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  rw [h1, inv_div, add_div, div_self hx0, one_div, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

omit [Fintype E_q] [DecidableEq E_q] in
private lemma denom_v12Param_shift {z yt : E_q} (hz0 : z ≠ 0) :
    ((yt + z) ^ 2 + (yt + z)) * (z⁻¹ + 1 + 1) ^ 2 + (z⁻¹ + 1) = (yt ^ 2 + yt) * (z⁻¹) ^ 2 := by
  have h1 : z⁻¹ + 1 + 1 = z⁻¹ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h2 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
  have h3 : z * (z⁻¹) ^ 2 = z⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
  rw [h1, add_sq_charTwo]
  calc (yt ^ 2 + z ^ 2 + (yt + z)) * (z⁻¹) ^ 2 + (z⁻¹ + 1)
      = (yt ^ 2 + yt) * (z⁻¹) ^ 2 + (z ^ 2 * (z⁻¹) ^ 2 + 1) + (z * (z⁻¹) ^ 2 + z⁻¹) := by ring
    _ = (yt ^ 2 + yt) * (z⁻¹) ^ 2 := by
        rw [h2, h3, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]

omit [Fintype E_q] [DecidableEq E_q] in
private lemma inv_mul_sq_add_self_self {z : E_q} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (z * (z ^ 2 + z))⁻¹ = (z + 1)⁻¹ + ((z⁻¹) ^ 2 + z⁻¹) := by
  have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (CharTwo.add_eq_zero.mp h)
  have hzz : z * (z ^ 2 + z) = z ^ 2 * (z + 1) := by ring
  have hden : z ^ 2 * (z + 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz0) hz1'
  rw [hzz, ← one_div, div_eq_iff hden]
  calc (1 : E_q) = (z ^ 2 + z ^ 2) + (z + z) + 1 := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, zero_add]
    _ = z ^ 2 + (z + 1) + z * (z + 1) := by ring
    _ = (z + 1)⁻¹ * (z + 1) * z ^ 2 + ((z⁻¹) ^ 2 * z ^ 2) * (z + 1) + (z⁻¹ * z) * z * (z + 1) := by
          rw [inv_mul_cancel₀ hz1', ← mul_pow, inv_mul_cancel₀ hz0, one_pow]; ring
    _ = ((z + 1)⁻¹ + ((z⁻¹) ^ 2 + z⁻¹)) * (z ^ 2 * (z + 1)) := by ring

/-- Weighted Kloosterman evaluation of the $r \ne 1$ slice of `v12ParamPairs E_q`. -/
lemma sum_v12ParamPairs_filter_fst_ne_one : ∑ q ∈ (v12ParamPairs E_q).filter (fun q ↦ ¬q.1 = 1),
      2 * stdAddChar₂ E_q (v1Pair (v12ParamMap q) + v2Pair (v12ParamMap q)) =
    ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1, (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) *
        (kloostermanEq E_q z⁻¹ - 1 - 2 * stdAddChar₂ E_q ((z + 1)⁻¹)) := by
  let Z : Finset E_q := ((Finset.univ.erase (0 : E_q)).erase 1).filter fun z : E_q ↦
      stdAddChar₂ E_q (1 + (z + 1)⁻¹) = -1
  have hmaps : ∀ q ∈ (v12ParamPairs E_q).filter (fun q ↦ ¬q.1 = 1), (q.1 + 1)⁻¹ ∈ Z := by
    intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_mem, hr1⟩
    rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hr_ψ, _, _, _⟩
    have hr0 : q.1 ≠ 0 := ne_zero_of_stdAddChar₂_inv hr_ψ
    have hr1' : q.1 + 1 ≠ 0 := fun h ↦ hr1 (CharTwo.add_eq_zero.mp h)
    refine Finset.mem_filter.mpr ⟨mem_erase_zero_one_iff.mpr
      ⟨fun h ↦ hr0 (add_right_cancel ((inv_eq_one.mp h).trans (zero_add 1).symm)),
       inv_ne_zero hr1'⟩, ?_⟩
    rw [one_add_inv_add_one_inv hr0 hr1, hr_ψ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ z ∈ Z,
      (∑ q ∈ ((v12ParamPairs E_q).filter (fun q ↦ ¬q.1 = 1)).filter (fun q ↦ (q.1 + 1)⁻¹ = z),
        2 * stdAddChar₂ E_q (v1Pair (v12ParamMap q) + v2Pair (v12ParamMap q))) =
      2 * (kloostermanEq E_q z⁻¹ - 1 - 2 * stdAddChar₂ E_q ((z + 1)⁻¹)) := by
    intro z hz; rcases Finset.mem_filter.mp hz with ⟨hz_er, hz_ψ⟩
    rcases mem_erase_zero_one_iff.mp hz_er with ⟨hz1, hz0⟩
    have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (CharTwo.add_eq_zero.mp h)
    let Y : Finset E_q := (((Finset.univ.erase (0 : E_q)).erase 1).erase z).erase (z + 1)
    rw [← Finset.mul_sum]; congr 1
    refine Eq.trans (b := ∑ yt ∈ Y, stdAddChar₂ E_q ((z * (yt ^ 2 + yt))⁻¹))
      (Finset.sum_bij (fun q _ ↦ q.2 + z) ?_ ?_ ?_ ?_) ?_
    · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_f, hqz⟩
      rcases Finset.mem_filter.mp hq_f with ⟨hq_mem, _⟩
      rcases (Finset.mem_filter.mp hq_mem).2 with ⟨_, hy0, hy1, hs0⟩
      have hr1_eq : q.1 + 1 = z⁻¹ := inv_injective (by rw [hqz, inv_inv])
      have hr_eq : q.1 = z⁻¹ + 1 := by rw [← hr1_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hy_eq : q.2 = (q.2 + z) + z := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hr_eq, hy_eq, denom_v12Param_shift hz0] at hs0
      have hu_yt : (q.2 + z) ^ 2 + (q.2 + z) ≠ 0 := left_ne_zero_of_mul hs0
      have hyt0 : q.2 + z ≠ 0 := fun h ↦ hu_yt (by rw [h, zero_pow (by decide), add_zero])
      have hyt1 : q.2 + z ≠ 1 := fun h ↦ hu_yt (by rw [h, one_pow, CharTwo.add_self_eq_zero])
      have hyt_z : q.2 + z ≠ z := fun h ↦ hy0 (add_right_cancel (h.trans (zero_add z).symm))
      have hyt_z1 : q.2 + z ≠ z + 1 := fun h ↦ hy1 (add_right_cancel (h.trans (add_comm z 1)))
      exact Finset.mem_erase.mpr ⟨hyt_z1, Finset.mem_erase.mpr ⟨hyt_z,
        mem_erase_zero_one_iff.mpr ⟨hyt1, hyt0⟩⟩⟩
    · intro q₁ hq₁ q₂ hq₂ h
      have hr₁ : (q₁.1 + 1)⁻¹ = z := (Finset.mem_filter.mp hq₁).2
      have hr₂ : (q₂.1 + 1)⁻¹ = z := (Finset.mem_filter.mp hq₂).2
      exact Prod.ext (add_right_cancel (inv_injective (hr₁.trans hr₂.symm))) (add_right_cancel h)
    · intro yt hyt
      rcases Finset.mem_erase.mp hyt with ⟨hyt_z1, hyt2⟩
      rcases Finset.mem_erase.mp hyt2 with ⟨hyt_z, hyt3⟩
      rcases mem_erase_zero_one_iff.mp hyt3 with ⟨hyt1, hyt0⟩
      let r : E_q := z⁻¹ + 1; let y : E_q := yt + z
      have hr1_eq : r + 1 = z⁻¹ := by dsimp [r]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hr1 : r ≠ 1 := fun h ↦ hz0 (inv_eq_zero.mp (by
        rw [← hr1_eq, h, CharTwo.add_self_eq_zero]))
      have hr_inv : r⁻¹ = 1 + (z + 1)⁻¹ := by
        have h1 := one_add_inv_add_one_inv hz0 hz1
        have hr_z : r = (1 + (z + 1)⁻¹)⁻¹ := by
          dsimp [r]; rw [← h1, add_comm (z + 1)⁻¹ 1, add_comm 1 _, add_assoc,
            CharTwo.add_self_eq_zero, add_zero]
        rw [hr_z, inv_inv]
      have hy0 : y ≠ 0 := fun h ↦ hyt_z (CharTwo.add_eq_zero.mp h)
      have hy1 : y ≠ 1 := fun (h : yt + z = 1) ↦ hyt_z1 (CharTwo.add_eq_zero.mp (by
        calc yt + (z + 1) = (yt + z) + 1 := by ring
          _ = 0 := by rw [h, CharTwo.add_self_eq_zero]))
      have hs0 : (y ^ 2 + y) * (r + 1) ^ 2 + r ≠ 0 := by
        dsimp [y, r]; rw [denom_v12Param_shift hz0]
        exact mul_ne_zero (sq_add_self_ne_zero hyt0 hyt1) (pow_ne_zero 2 (inv_ne_zero hz0))
      refine ⟨(r, y), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_inv ▸ hz_ψ, hy0, hy1, hs0⟩, hr1⟩,
         by rw [hr1_eq, inv_inv]⟩,
        by dsimp [y]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
    · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_f, hqz⟩
      rcases Finset.mem_filter.mp hq_f with ⟨hq_mem, _⟩
      rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hr_ψ, hy0, hy1, hs0⟩
      rw [v1Pair_add_v2Pair_v12ParamMap (mul_add_one_ne_zero_of_stdAddChar₂_inv hr_ψ) hy0 hy1 hs0,
        stdAddChar₂_add, stdAddChar₂_sq_add_self, mul_one]
      have hr1_eq : q.1 + 1 = z⁻¹ := inv_injective (by rw [hqz, inv_inv])
      have hr_eq : q.1 = z⁻¹ + 1 := by rw [← hr1_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have hden_eq : (q.2 ^ 2 + q.2) * (q.1 + 1) ^ 2 + q.1 =
          ((q.2 + z) ^ 2 + (q.2 + z)) * (z⁻¹) ^ 2 := by
        have hy_eq : q.2 = (q.2 + z) + z := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        calc (q.2 ^ 2 + q.2) * (q.1 + 1) ^ 2 + q.1
            = (((q.2 + z) + z) ^ 2 + ((q.2 + z) + z)) * (z⁻¹ + 1 + 1) ^ 2 + (z⁻¹ + 1) := by
              rw [← hy_eq, ← hr_eq]
          _ = ((q.2 + z) ^ 2 + (q.2 + z)) * (z⁻¹) ^ 2 := denom_v12Param_shift hz0
      congr 1; rw [hden_eq, hr1_eq]; have h3 : (z⁻¹) ^ 3 = z⁻¹ * (z⁻¹) ^ 2 := by ring
      rw [h3, mul_div_mul_right _ _ (pow_ne_zero 2 (inv_ne_zero hz0)), div_eq_mul_inv, ← mul_inv]
    · have hz1_mem : z + 1 ∈ ((Finset.univ.erase (0 : E_q)).erase 1).erase z := Finset.mem_erase.mpr
        ⟨fun h ↦ one_ne_zero (add_left_cancel (a := z) (h.trans (add_zero z).symm)),
         mem_erase_zero_one_iff.mpr
          ⟨fun h ↦ hz0 (add_right_cancel (h.trans (zero_add 1).symm)), hz1'⟩⟩
      have ha1 := Finset.add_sum_erase ((Finset.univ.erase (0 : E_q)).erase 1)
        (fun yt : E_q ↦ stdAddChar₂ E_q ((z * (yt ^ 2 + yt))⁻¹)) hz_er
      have ha2 := Finset.add_sum_erase (((Finset.univ.erase (0 : E_q)).erase 1).erase z)
        (fun yt : E_q ↦ stdAddChar₂ E_q ((z * (yt ^ 2 + yt))⁻¹)) hz1_mem
      have hval_z : stdAddChar₂ E_q ((z * (z ^ 2 + z))⁻¹) = stdAddChar₂ E_q ((z + 1)⁻¹) := by
        rw [inv_mul_sq_add_self_self hz0 hz1, stdAddChar₂_add, stdAddChar₂_sq_add_self, mul_one]
      have hval_z1 : stdAddChar₂ E_q ((z * ((z + 1) ^ 2 + (z + 1)))⁻¹) =
          stdAddChar₂ E_q ((z + 1)⁻¹) := by
        have hsq : (z + 1) ^ 2 + (z + 1) = z ^ 2 + z := by
          rw [add_sq_charTwo, one_pow, ← add_zero (z ^ 2 + z), ← CharTwo.add_self_eq_zero (1 : E_q)]
          ring
        rw [hsq, hval_z]
      rw [hval_z, sum_erase_zero_one_stdAddChar₂_inv_mul_sq_add_self hz0] at ha1
      rw [hval_z1] at ha2; dsimp [Y]; linear_combination ha1 + ha2
  rw [Finset.sum_congr rfl hfib]; dsimp [Z]
  exact sum_filter_stdAddChar₂_eq_neg_one ((Finset.univ.erase (0 : E_q)).erase 1)
    (fun z ↦ 1 + (z + 1)⁻¹) (fun z ↦ kloostermanEq E_q z⁻¹ - 1 - 2 * stdAddChar₂ E_q ((z + 1)⁻¹))

private lemma sum_erase_zero_one_stdAddChar₂_inv_add_one :
    ∑ z ∈ (Finset.univ.erase (0 : E_q)).erase 1, stdAddChar₂ E_q ((z + 1)⁻¹) =
      -1 - stdAddChar₂ E_q 1 := by
  rw [← sum_erase_zero_one_v1Pair_zero (E_q := E_q)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rcases mem_erase_zero_one_iff.mp hz with ⟨hz1, hz0⟩; rw [v1Pair_zero_sq hz0 hz1, stdAddChar₂_sq]

/-- For even $m \ge 1$ ($|E_q| = q = 2^m$), the joint $v_1 + v_2$ character sum over $E_q$
evaluates to $-q \tau_m - 1$. -/
theorem sum_v1Pair_add_v2Pair_of_even {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard_q : Fintype.card E_q = q) :
    (∑ x ∈ (Finset.univ.erase (0 : E_q)).erase 1,
      stdAddChar₂ E_q (v1Pair (0, x ^ 2) + v2Pair (0, x ^ 2))) +
      (∑ p ∈ offDiagPairs E_q, 2 * stdAddChar₂ E_q (v1Pair p + v2Pair p)) =
      -(q : ℂ) * (tauSeq m : ℂ) - 1 := by
  have hψ1 : stdAddChar₂ E_q 1 = 1 := stdAddChar₂_one_of_even hq heven hcard_q
  rw [sum_erase_zero_one_v1Pair_add_v2Pair_zero,
    ← Finset.sum_filter_add_sum_filter_not (offDiagPairs E_q) (fun p ↦ p.1 = 1),
    sum_offDiagPairs_filter_fst_eq_one hcard_q, hψ1,
    sum_offDiagPairs_filter_fst_ne_one_eq_sum_v12ParamPairs,
    ← Finset.sum_filter_add_sum_filter_not (v12ParamPairs E_q) (fun q ↦ q.1 = 1)]
  have hr1_empty : ∑ q ∈ (v12ParamPairs E_q).filter (fun q ↦ q.1 = 1),
        2 * stdAddChar₂ E_q (v1Pair (v12ParamMap q) + v2Pair (v12ParamMap q)) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hr1⟩
      have hr_ψ := (Finset.mem_filter.mp hq_mem).2.1
      rw [hr1, inv_one, hψ1] at hr_ψ; norm_num at hr_ψ
  rw [hr1_empty, zero_add, sum_v12ParamPairs_filter_fst_ne_one]
  have hsplit : ∀ z : E_q, (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) *
        (kloostermanEq E_q z⁻¹ - 1 - 2 * stdAddChar₂ E_q ((z + 1)⁻¹)) =
      (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ +
        (1 - stdAddChar₂ E_q ((z + 1)⁻¹)) := fun z ↦ by
    have hw_eq : stdAddChar₂ E_q (1 + (z + 1)⁻¹) = stdAddChar₂ E_q ((z + 1)⁻¹) := by
      rw [stdAddChar₂_add, hψ1, one_mul]
    rw [hw_eq]; linear_combination 2 * stdAddChar₂_apply_sq (E_q := E_q) ((z + 1)⁻¹)
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib,
    sum_one_sub_stdAddChar₂_mul_kloostermanEq_inv_of_even hq heven hcard_q,
    quadricCharSum_eq_of_even hq hm heven hcard_q, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, card_erase_zero_one hq hm hcard_q, mul_one,
    sum_erase_zero_one_stdAddChar₂_inv_add_one, hψ1]
  push_cast; ring

/-- For odd $m \ge 1$ ($|E_q| = q = 2^m$), the joint $v_1 + v_2$ character sum over $E_q$
evaluates to $-q \tau_m + 1$. -/
theorem sum_v1Pair_add_v2Pair_of_odd {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard_q : Fintype.card E_q = q) :
    (∑ x ∈ (Finset.univ.erase (0 : E_q)).erase 1,
      stdAddChar₂ E_q (v1Pair (0, x ^ 2) + v2Pair (0, x ^ 2))) +
      (∑ p ∈ offDiagPairs E_q, 2 * stdAddChar₂ E_q (v1Pair p + v2Pair p)) =
      -(q : ℂ) * (tauSeq m : ℂ) + 1 := by
  have hψ1 : stdAddChar₂ E_q 1 = -1 := stdAddChar₂_one_of_odd hq hodd hcard_q
  rw [sum_erase_zero_one_v1Pair_add_v2Pair_zero,
    ← Finset.sum_filter_add_sum_filter_not (offDiagPairs E_q) (fun p ↦ p.1 = 1),
    sum_offDiagPairs_filter_fst_eq_one hcard_q, hψ1,
    sum_offDiagPairs_filter_fst_ne_one_eq_sum_v12ParamPairs,
    ← Finset.sum_filter_add_sum_filter_not (v12ParamPairs E_q) (fun q ↦ q.1 = 1)]
  have hr1_sum : ∑ q ∈ (v12ParamPairs E_q).filter (fun q ↦ q.1 = 1),
        2 * stdAddChar₂ E_q (v1Pair (v12ParamMap q) + v2Pair (v12ParamMap q)) =
      2 * ((q : ℂ) - 2) := by
    refine Eq.trans (Finset.sum_bij (fun q _ ↦ q.2) ?_
      (fun q₁ hq₁ q₂ hq₂ h ↦
        Prod.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) h) ?_ ?_)
      (by rw [Finset.sum_const, nsmul_eq_mul, card_erase_zero_one hq hm hcard_q, mul_comm])
    · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_mem, _⟩
      rcases (Finset.mem_filter.mp hq_mem).2 with ⟨_, hy0, hy1, _⟩
      exact mem_erase_zero_one_iff.mpr ⟨hy1, hy0⟩
    · intro y hy; rcases mem_erase_zero_one_iff.mp hy with ⟨hy1, hy0⟩
      refine ⟨(1, y), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [inv_one, hψ1], hy0, hy1, ?_⟩, rfl⟩, rfl⟩
      rw [CharTwo.add_self_eq_zero, zero_pow (by decide), mul_zero, zero_add]; exact one_ne_zero
    · intro q hq; rcases Finset.mem_filter.mp hq with ⟨hq_mem, hr1⟩
      rcases (Finset.mem_filter.mp hq_mem).2 with ⟨hr_ψ, hy0, hy1, hs0⟩
      rw [v1Pair_add_v2Pair_v12ParamMap (mul_add_one_ne_zero_of_stdAddChar₂_inv hr_ψ) hy0 hy1 hs0,
        hr1, CharTwo.add_self_eq_zero]; simp
  rw [hr1_sum, sum_v12ParamPairs_filter_fst_ne_one]
  have hsplit : ∀ z : E_q, (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) *
        (kloostermanEq E_q z⁻¹ - 1 - 2 * stdAddChar₂ E_q ((z + 1)⁻¹)) =
      (1 - stdAddChar₂ E_q (1 + (z + 1)⁻¹)) * kloostermanEq E_q z⁻¹ -
        3 * (1 + stdAddChar₂ E_q ((z + 1)⁻¹)) := fun z ↦ by
    have hw_eq : stdAddChar₂ E_q (1 + (z + 1)⁻¹) = -stdAddChar₂ E_q ((z + 1)⁻¹) := by
      rw [stdAddChar₂_add, hψ1, neg_one_mul]
    rw [hw_eq]; linear_combination -2 * stdAddChar₂_apply_sq (E_q := E_q) ((z + 1)⁻¹)
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_one_sub_stdAddChar₂_mul_kloostermanEq_inv_of_odd hq hodd hcard_q,
    quadricCharSum_eq_of_odd hq hm hodd hcard_q, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, card_erase_zero_one hq hm hcard_q, mul_one,
    sum_erase_zero_one_stdAddChar₂_inv_add_one, hψ1]
  push_cast; ring

end JointV1V2Sum

/-! ### Section 5: Main off-diagonal character-sum evaluations over $F$ -/

section MainEvaluations

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}

/-- For odd $m \ge 1$, the single-invariant off-diagonal character sum evaluates to
$\sum_{\xi \in \Xi} \psi_q(v_1(\xi)) = q - 2$. -/
theorem sum_offDiagXiFinset_v1Xi_of_odd
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card F = q ^ 2) :
    ∑ ξ ∈ offDiagXiFinset F q, stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Xi hq hm hcard ξ) =
      (q : ℂ) - 2 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  simp_rw [← v1Pair_xiTraceNorm_eq hq hm hcard]; rw [sum_offDiagXiFinset_xiTraceNorm hq hm hcard
    (fun p ↦ stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Pair p))]
  exact sum_v1Pair_of_odd hq hm hodd (card_fqSubfield hq hm hcard)

/-- For even $m \ge 1$, the joint off-diagonal character sum evaluates to
$\sum_{\xi \in \Xi} \psi_q(v_1(\xi) + v_2(\xi)) = -q \tau_m - 1$. -/
theorem sum_offDiagXiFinset_v1Xi_add_v2Xi_of_even
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m) (hcard : Fintype.card F = q ^ 2) :
    ∑ ξ ∈ offDiagXiFinset F q, stdAddChar₂ (fqSubfield F q m hq hm hcard)
        (v1Xi hq hm hcard ξ + v2Xi hq hm hcard ξ) =
      -(q : ℂ) * (tauSeq m : ℂ) - 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  simp_rw [← v1Pair_xiTraceNorm_eq hq hm hcard, ← v2Pair_xiTraceNorm_eq hq hm hcard]
  rw [sum_offDiagXiFinset_xiTraceNorm hq hm hcard
    (fun p ↦ stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Pair p + v2Pair p))]
  exact sum_v1Pair_add_v2Pair_of_even hq hm heven (card_fqSubfield hq hm hcard)

/-- For odd $m \ge 1$, the joint off-diagonal character sum evaluates to
$\sum_{\xi \in \Xi} \psi_q(v_1(\xi) + v_2(\xi)) = -q \tau_m + 1$. -/
theorem sum_offDiagXiFinset_v1Xi_add_v2Xi_of_odd
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card F = q ^ 2) :
    ∑ ξ ∈ offDiagXiFinset F q, stdAddChar₂ (fqSubfield F q m hq hm hcard)
        (v1Xi hq hm hcard ξ + v2Xi hq hm hcard ξ) =
      -(q : ℂ) * (tauSeq m : ℂ) + 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  simp_rw [← v1Pair_xiTraceNorm_eq hq hm hcard, ← v2Pair_xiTraceNorm_eq hq hm hcard]
  rw [sum_offDiagXiFinset_xiTraceNorm hq hm hcard
    (fun p ↦ stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Pair p + v2Pair p))]
  exact sum_v1Pair_add_v2Pair_of_odd hq hm hodd (card_fqSubfield hq hm hcard)

end MainEvaluations

end Papers.arxiv_2604_13967

end

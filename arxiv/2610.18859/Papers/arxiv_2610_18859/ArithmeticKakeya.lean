module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dahia, "Szemerédi's theorem with
   random differences and Arithmetic Kakeya", arXiv:2610.18859,
   https://arxiv.org/abs/2610.18859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_18859.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev

/-!
# Green–Ruzsa Arithmetic Kakeya Construction

This module formalizes the Green–Ruzsa arithmetic Kakeya construction cited in Gabriel Dahia's
*Szemerédi's theorem with random differences and Arithmetic Kakeya* (`arXiv:2610.18859v1`),
proved under standard Lean axioms:

1. **Iterated logarithm bounds**: positivity and monotonicity of $\log \log k$ for $k \ge 3$.
2. **Quadratic range bound modulo odd primes**: for every odd prime $p \ge 3$ and shift $j \in
   \mathbb{N}$, the image of $z \mapsto z^2 + j z$ on $\mathbb{Z}/p\mathbb{Z}$ has cardinality at
   most $(p + 1)/2 \le \frac{2}{3} p$.
3. **Modular base block via the Chinese remainder theorem**: for any finite set $\mathcal{P}$ of
   odd primes with product $Q = \prod_{p \in \mathcal{P}} p$, choosing starting points
   $a_0(r) = r^2 \bmod Q$ produces $Y_0 \subseteq [0, k Q)$ containing a $k$-term arithmetic
   progression of common difference $r$ for every $r < Q$, with $|Y_0| \le k^2 (2/3)^{|\mathcal{P}|}
   Q$.
4. **Chebyshev prime-product optimization and base-$Q$ digit lifting**: taking $\mathcal{P}$ to be
   the odd primes up to $M \asymp \log k \cdot \log \log k$ bounds $|Y_0| \le Q^{1 - c_1 /
   \log \log k}$, and lifting via base-$Q$ expansions yields $Y \subseteq [1, C_k n]$ of size at
   most $n^{1 - c / \log \log k}$ containing a $k$-term progression of step $d$ for every
   $d \in [n]$.

## Main declarations

- `Papers.arxiv_2610_18859.log_log_pos_of_three_le`,
  `Papers.arxiv_2610_18859.log_log_mono_of_three_le`
- `Papers.arxiv_2610_18859.card_image_sq_add_mul_zmod_le`,
  `Papers.arxiv_2610_18859.card_image_sq_add_mul_zmod_real_le`
- `Papers.arxiv_2610_18859.exists_modular_kakeya_block`
- `Papers.arxiv_2610_18859.green_ruzsa_arithmetic_kakeya_explicit`,
  `Papers.arxiv_2610_18859.green_ruzsa_arithmetic_kakeya_explicit_diffFinset`
- `Papers.arxiv_2610_18859.green_ruzsa_arithmetic_kakeya`,
  `Papers.arxiv_2610_18859.green_ruzsa_arithmetic_kakeya_diffFinset`

## Source correspondence

- `main.tex`, Section 2 (lines 246–265), together with the one-page
  base-$Q$ quadratic modular construction of B. Green and I. Z. Ruzsa (*Period. Math. Hungar.*
  78(2), 135–151, 2019): `card_image_sq_add_mul_zmod_le`, `exists_modular_kakeya_block`,
  `green_ruzsa_arithmetic_kakeya_explicit`, `green_ruzsa_arithmetic_kakeya`, and
  `green_ruzsa_arithmetic_kakeya_diffFinset`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_18859

/-! ### Iterated logarithm positivity and monotonicity -/

/-- For every integer $k \ge 3$, $\log k > 1$. -/
private lemma one_lt_log_of_three_le {k : ℕ} (hk : 3 ≤ k) : 1 < Real.log (k : ℝ) := by
  have hk_gt : Real.exp 1 < (k : ℝ) :=
    Real.exp_one_lt_three.trans_le (by exact_mod_cast hk)
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hk_gt

/-- For every integer $k \ge 3$, the iterated logarithm $\log \log k$ is strictly positive. -/
theorem log_log_pos_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    0 < Real.log (Real.log (k : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hk)

/-- Monotonicity of $\log \log k$ for integers $3 \le k \le m$. -/
theorem log_log_mono_of_three_le {k m : ℕ} (hk : 3 ≤ k) (hkm : k ≤ m) :
    Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (m : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := ( zero_lt_one.trans (one_lt_log_of_three_le hk) )
  exact Real.log_le_log hlog_pos (Real.log_le_log hk_pos (by exact_mod_cast hkm))

/-! ### Step A: Quadratic range bound modulo odd primes -/

/-- Typeclass-free finite image of $z \mapsto z^2 + j z$ in `ZMod p` over `{0, ..., p - 1}`. -/
private def quadImageZMod (p j : ℕ) : Finset (ZMod p) :=
  (Finset.range p).image (fun z : ℕ ↦ (z : ZMod p) ^ 2 + (j : ZMod p) * (z : ZMod p))

private lemma quadImageZMod_eq_univ_image (p : ℕ) [Fact p.Prime] (j : ℕ) :
    quadImageZMod p j =
      Finset.univ.image (fun z : ZMod p ↦ z ^ 2 + (j : ZMod p) * z) := by
  ext y
  simp only [quadImageZMod, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, _, rfl⟩
    exact ⟨(r : ZMod p), rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, ZMod.val_lt z, by simp⟩

/-- For any odd prime $p \ge 3$ and any $j \in \mathbb{N}$, the quadratic polynomial
$z \mapsto z^2 + j z$ on $\mathbb{Z}/p\mathbb{Z}$ takes at most $(p + 1) / 2$ distinct values. -/
theorem card_image_sq_add_mul_zmod_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (j : ℕ) :
    2 * #(Finset.univ.image (fun z : ZMod p ↦ z ^ 2 + (j : ZMod p) * z)) ≤ p + 1 := by
  let f : ZMod p → ZMod p := fun z ↦ z ^ 2 + (j : ZMod p) * z
  let τ : ZMod p → ZMod p := fun z ↦ -z - (j : ZMod p)
  let R : Finset (ZMod p) := Finset.univ.image f
  let Fix : Finset (ZMod p) := Finset.univ.filter (fun z : ZMod p ↦ τ z = z)
  have hfτ : ∀ z : ZMod p, f (τ z) = f z := fun z ↦ by
    dsimp [f, τ]
    ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2cast : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2cast
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hFix_le : #Fix ≤ 1 := by
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have h₁ : τ z₁ = z₁ := (Finset.mem_filter.mp hz₁).2
    have h₂ : τ z₂ = z₂ := (Finset.mem_filter.mp hz₂).2
    have hmul : (2 : ZMod p) * (z₁ - z₂) = 0 := by
      calc
        (2 : ZMod p) * (z₁ - z₂) = (z₁ - τ z₁) - (z₂ - τ z₂) := by
          dsimp [τ]
          ring
        _ = 0 := by rw [h₁, h₂]; ring
    rcases mul_eq_zero.mp hmul with h20 | hsub
    · exact absurd h20 h2ne
    · exact sub_eq_zero.mp hsub
  have hsum_univ :
      ∑ y ∈ R, #(Finset.univ.filter (fun z : ZMod p ↦ f z = y)) = p := by
    have hcard := Finset.card_eq_sum_card_image f (Finset.univ : Finset (ZMod p))
    rw [Finset.card_univ, ZMod.card p] at hcard
    exact hcard.symm
  have hsum_fix :
      ∑ y ∈ R, #(Fix.filter (fun z : ZMod p ↦ f z = y)) = #Fix := by
    have hsub : Fix.image f ⊆ R := Finset.image_subset_image (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · exact (Finset.card_eq_sum_card_image f Fix).symm
    · intro y _ hy
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hfy
      exact hy (Finset.mem_image.mpr ⟨z, hz, hfy⟩)
  have hfiber_ge : ∀ y ∈ R,
      2 ≤ #(Finset.univ.filter (fun z : ZMod p ↦ f z = y)) +
        #(Fix.filter (fun z : ZMod p ↦ f z = y)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
    by_cases hτz : τ z = z
    · have h1 : 1 ≤ #(Finset.univ.filter (fun w : ZMod p ↦ f w = f z)) :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩⟩
      have h2 : 1 ≤ #(Fix.filter (fun w : ZMod p ↦ f w = f z)) :=
        Finset.card_pos.mpr
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hτz⟩, rfl⟩⟩
      omega
    · have hpair : ({z, τ z} : Finset (ZMod p)) ⊆
          Finset.univ.filter (fun w : ZMod p ↦ f w = f z) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hweq | hw'
        · rw [hweq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩
        · rw [Finset.mem_singleton.mp hw']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ (τ z), hfτ z⟩
      have hcard2 : 2 ≤ #(Finset.univ.filter (fun w : ZMod p ↦ f w = f z)) := by
        have hcp : #({z, τ z} : Finset (ZMod p)) = 2 := Finset.card_pair (Ne.symm hτz)
        exact hcp ▸ Finset.card_le_card hpair
      omega
  calc
    2 * #R = ∑ _y ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ R, (#(Finset.univ.filter (fun z : ZMod p ↦ f z = y)) +
          #(Fix.filter (fun z : ZMod p ↦ f z = y))) := Finset.sum_le_sum hfiber_ge
    _ = (∑ y ∈ R, #(Finset.univ.filter (fun z : ZMod p ↦ f z = y))) +
          ∑ y ∈ R, #(Fix.filter (fun z : ZMod p ↦ f z = y)) := Finset.sum_add_distrib
    _ = p + #Fix := by rw [hsum_univ, hsum_fix]
    _ ≤ p + 1 := Nat.add_le_add_left hFix_le p

/-- Real-valued corollary of `card_image_sq_add_mul_zmod_le`: for every prime $p \ge 3$ and
$j \in \mathbb{N}$, the image of $z \mapsto z^2 + j z$ in $\mathbb{Z}/p\mathbb{Z}$ has size at most
$\frac{2}{3} p$. -/
theorem card_image_sq_add_mul_zmod_real_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (j : ℕ) :
    (#(Finset.univ.image (fun z : ZMod p ↦ z ^ 2 + (j : ZMod p) * z)) : ℝ) ≤
      (2 / 3 : ℝ) * (p : ℝ) := by
  have hnat : 3 * #(Finset.univ.image (fun z : ZMod p ↦ z ^ 2 + (j : ZMod p) * z)) ≤ 2 * p := by
    have h2 := card_image_sq_add_mul_zmod_le hp3 j
    omega
  have hreal : (3 : ℝ) *
      (#(Finset.univ.image (fun z : ZMod p ↦ z ^ 2 + (j : ZMod p) * z)) : ℝ) ≤
      2 * (p : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma card_quadImageZMod_real_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (j : ℕ) :
    (#(quadImageZMod p j) : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [quadImageZMod_eq_univ_image]
  exact card_image_sq_add_mul_zmod_real_le hp3 j

/-! ### Step B: Modular base block via the Chinese remainder theorem -/

private lemma prod_primes_dvd_of_forall_dvd {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {m : ℕ} (hdvd : ∀ p ∈ P, p ∣ m) :
    (∏ p ∈ P, p) ∣ m := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hP q (Finset.mem_insert_of_mem hq))).mpr
          fun hpq ↦ hps (hpq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq ↦ hP q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))

private lemma mod_prod_primes_eq_of_zmod_eq {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {x y : ℕ}
    (hxy : ∀ p : P, (x : ZMod p.1) = (y : ZMod p.1)) :
    x % (∏ p ∈ P, p) = y % (∏ p ∈ P, p) := by
  let Q := ∏ p ∈ P, p
  have hdvd_diff : ∀ {u v : ℕ}, u ≤ v →
      (∀ p : P, (u : ZMod p.1) = (v : ZMod p.1)) → Q ∣ v - u := by
    intro u v huv heq
    refine prod_primes_dvd_of_forall_dvd hP fun p hp ↦ ?_
    have hsub : ((v - u : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub huv, heq ⟨p, hp⟩, sub_self]
    exact (ZMod.natCast_eq_zero_iff (v - u) p).mp hsub
  rcases le_total x y with hle | hle
  · rcases hdvd_diff hle hxy with ⟨c, hc⟩
    have hy : y = x + Q * c := by omega
    rw [hy, Nat.add_mul_mod_self_left]
  · rcases hdvd_diff hle (fun p ↦ (hxy p).symm) with ⟨c, hc⟩
    have hx : x = y + Q * c := by omega
    rw [hx, Nat.add_mul_mod_self_left]

/-- Modular Kakeya base block: for any $k \in \mathbb{N}$ and any finite set $P$ of odd primes
with product $Q = \prod_{p \in P} p$, there is a subset $Y_0 \subseteq [0, k Q)$
containing $(r^2 \bmod Q) + j r$ for all $r < Q$ and $j < k$, of cardinality at most
$k^2 (2 / 3)^{|P|} Q$. -/
theorem exists_modular_kakeya_block (k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    ∃ Y₀ : Finset ℕ,
      (∀ y ∈ Y₀, y < k * ∏ p ∈ P, p) ∧
      (∀ r < ∏ p ∈ P, p, ∀ j < k, (r ^ 2) % (∏ p ∈ P, p) + j * r ∈ Y₀) ∧
      (#Y₀ : ℝ) ≤ (k : ℝ) ^ 2 * (2 / 3 : ℝ) ^ #P * ((∏ p ∈ P, p : ℕ) : ℝ) := by
  let Q : ℕ := ∏ p ∈ P, p
  have hQpos : 0 < Q := Finset.prod_pos fun p hp ↦ by
    have := (hP p hp).2
    omega
  let Y₀ : Finset ℕ :=
    (Finset.range Q ×ˢ Finset.range k).image (fun rj ↦ (rj.1 ^ 2) % Q + rj.2 * rj.1)
  have hlt : ∀ r < Q, ∀ j < k, (r ^ 2) % Q + j * r < k * Q := by
    intro r hr j hj
    have hmod : (r ^ 2) % Q < Q := Nat.mod_lt _ hQpos
    have hjr : j * r ≤ j * Q := Nat.mul_le_mul_left j (le_of_lt hr)
    have h1j : (1 + j) * Q ≤ k * Q := Nat.mul_le_mul_right Q (by omega)
    calc
      (r ^ 2) % Q + j * r < Q + j * r := by omega
      _ ≤ Q + j * Q := Nat.add_le_add_left hjr Q
      _ = (1 + j) * Q := by ring
      _ ≤ k * Q := h1j
  refine ⟨Y₀, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨r, j⟩, hrj, rfl⟩
    rcases Finset.mem_product.mp hrj with ⟨hr, hj⟩
    exact hlt r (Finset.mem_range.mp hr) j (Finset.mem_range.mp hj)
  · intro r hr j hj
    exact Finset.mem_image.mpr
      ⟨(r, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr hj⟩, rfl⟩
  · let S : ℕ → Finset ℕ := fun j ↦ (Finset.range Q).image (fun r ↦ (r ^ 2) % Q + j * r)
    have hY₀_sub : Y₀ ⊆ (Finset.range k).biUnion S := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨r, j⟩, hrj, rfl⟩
      rcases Finset.mem_product.mp hrj with ⟨hr, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
    let Φ : ℕ → ℕ × ((p : P) → ZMod p.1) := fun x ↦ (x / Q, fun p ↦ (x : ZMod p.1))
    have hΦ_inj : Function.Injective Φ := by
      intro x y hxy
      have hdiv : x / Q = y / Q := congrArg Prod.fst hxy
      have hzmod : ∀ p : P, (x : ZMod p.1) = (y : ZMod p.1) :=
        congrFun (congrArg Prod.snd hxy)
      have hmod : x % Q = y % Q :=
        mod_prod_primes_eq_of_zmod_eq (fun p hp ↦ (hP p hp).1) hzmod
      rw [← Nat.div_add_mod x Q, ← Nat.div_add_mod y Q, hdiv, hmod]
    have hSj_le : ∀ j ∈ Finset.range k,
        (#(S j) : ℝ) ≤ (k : ℝ) * (2 / 3 : ℝ) ^ #P * (Q : ℝ) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      let T : Finset (ℕ × ((p : P) → ZMod p.1)) :=
        Finset.range k ×ˢ Fintype.piFinset (fun p : P ↦ quadImageZMod p.1 j)
      have hmap_sub : (S j).image Φ ⊆ T := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hxS, rfl⟩
        rcases Finset.mem_image.mp hxS with ⟨r, hrQ, rfl⟩
        have hr_lt : r < Q := Finset.mem_range.mp hrQ
        have hx_lt : (r ^ 2) % Q + j * r < Q * k := by
          rw [mul_comm Q k]
          exact hlt r hr_lt j hjk
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hx_lt), ?_⟩
        refine Fintype.mem_piFinset.mpr fun p ↦ ?_
        have hp_pos : 0 < p.1 := by
          have := (hP p.1 p.2).2
          omega
        have hp_dvd : p.1 ∣ Q := Finset.dvd_prod_of_mem (fun q ↦ q) p.2
        have hQ_zmod : (Q : ZMod p.1) = 0 := (ZMod.natCast_eq_zero_iff Q p.1).mpr hp_dvd
        have hmod_zmod : (((r ^ 2) % Q : ℕ) : ZMod p.1) = (r : ZMod p.1) ^ 2 := by
          have hdivmod := Nat.div_add_mod (r ^ 2) Q
          have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p.1)) hdivmod
          push_cast at hcast
          rw [hQ_zmod, zero_mul, zero_add] at hcast
          exact hcast
        have hr_mod : ((r % p.1 : ℕ) : ZMod p.1) = (r : ZMod p.1) := by
          have hdivmod := Nat.div_add_mod r p.1
          have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p.1)) hdivmod
          push_cast at hcast
          rw [ZMod.natCast_self, zero_mul, zero_add] at hcast
          exact hcast
        refine Finset.mem_image.mpr ⟨r % p.1, Finset.mem_range.mpr (Nat.mod_lt r hp_pos), ?_⟩
        dsimp [Φ]
        push_cast
        rw [hmod_zmod, hr_mod]
      have hcard_nat : #(S j) ≤ k * ∏ p ∈ P, #(quadImageZMod p j) := by
        calc
          #(S j) = #((S j).image Φ) := (Finset.card_image_of_injective (S j) hΦ_inj).symm
          _ ≤ #T := Finset.card_le_card hmap_sub
          _ = k * ∏ p : P, #(quadImageZMod p.1 j) := by
            simp [T, Fintype.card_piFinset]
          _ = k * ∏ p ∈ P, #(quadImageZMod p j) := by
            rw [Finset.univ_eq_attach, Finset.prod_attach P (fun p ↦ #(quadImageZMod p j))]
      have hcard_real : (#(S j) : ℝ) ≤ (k : ℝ) * ∏ p ∈ P, (#(quadImageZMod p j) : ℝ) := by
        exact_mod_cast hcard_nat
      have hprod_le : (∏ p ∈ P, (#(quadImageZMod p j) : ℝ)) ≤
          ∏ p ∈ P, ((2 / 3 : ℝ) * (p : ℝ)) := by
        gcongr with p hp
        exact card_quadImageZMod_real_le (hP p hp).1 (hP p hp).2 j
      calc
        (#(S j) : ℝ) ≤ (k : ℝ) * ∏ p ∈ P, (#(quadImageZMod p j) : ℝ) := hcard_real
        _ ≤ (k : ℝ) * ∏ p ∈ P, ((2 / 3 : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg k)
        _ = (k : ℝ) * ((2 / 3 : ℝ) ^ #P * ∏ p ∈ P, (p : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (k : ℝ) * (2 / 3 : ℝ) ^ #P * (Q : ℝ) := by
          dsimp [Q]
          push_cast
          ring
    have hY₀_nat : #Y₀ ≤ ∑ j ∈ Finset.range k, #(S j) :=
      (Finset.card_le_card hY₀_sub).trans Finset.card_biUnion_le
    have hY₀_real : (#Y₀ : ℝ) ≤ ∑ j ∈ Finset.range k, (#(S j) : ℝ) := by
      exact_mod_cast hY₀_nat
    calc
      (#Y₀ : ℝ) ≤ ∑ j ∈ Finset.range k, (#(S j) : ℝ) := hY₀_real
      _ ≤ ∑ _j ∈ Finset.range k, ((k : ℝ) * (2 / 3 : ℝ) ^ #P * (Q : ℝ)) :=
        Finset.sum_le_sum hSj_le
      _ = (k : ℝ) ^ 2 * (2 / 3 : ℝ) ^ #P * (Q : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### Step C: Chebyshev prime-product optimization -/

/-- Explicit absolute exponent constant $c_1 > 0$ governing the modular Kakeya block bound. -/
private noncomputable def kakeyaModConst : ℝ :=
  1 / (80 * (1 + 4 / Real.log (Real.log 3)))

private lemma kakeyaModConst_pos : 0 < kakeyaModConst := by
  have hlog3 : 0 < Real.log (Real.log 3) := log_log_pos_of_three_le (le_refl 3)
  unfold kakeyaModConst
  positivity

/-- Choosing $P = (\mathrm{primesLE}\;M) \setminus \{2\}$ for
$M = \lceil 200 \log k (\log \log k + 4) \rceil$ produces an odd-prime product $Q \ge 3$ and a
modular Kakeya block $Y_0 \subseteq [0, k Q)$ of cardinality at most
$Q^{1 - c_1 / \log \log k}$. -/
private theorem exists_chebyshev_kakeya_block {k : ℕ} (hk : 3 ≤ k) :
    ∃ Q : ℕ, 3 ≤ Q ∧
      ∃ Y₀ : Finset ℕ,
        (∀ y ∈ Y₀, y < k * Q) ∧
        (∀ r < Q, ∀ j < k, (r ^ 2) % Q + j * r ∈ Y₀) ∧
        (#Y₀ : ℝ) ≤ (Q : ℝ) ^ (1 - kakeyaModConst / Real.log (Real.log (k : ℝ))) := by
  let L₁ : ℝ := Real.log (k : ℝ)
  have hL₁_gt_one : 1 < L₁ := one_lt_log_of_three_le hk
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁_gt_one
  have hlogL₁_pos : 0 < Real.log L₁ := Real.log_pos hL₁_gt_one
  have hlog3_pos : 0 < Real.log (Real.log 3) := log_log_pos_of_three_le (le_refl 3)
  have hlog3_le : Real.log (Real.log 3) ≤ Real.log L₁ :=
    log_log_mono_of_three_le (le_refl 3) hk
  let L₂ : ℝ := Real.log L₁ + 4
  have hL₂_gt_four : 4 < L₂ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  let κ₀ : ℝ := 1 + 4 / Real.log (Real.log 3)
  have hκ₀_pos : 0 < κ₀ := by positivity
  have hL₂_le : L₂ ≤ κ₀ * Real.log L₁ := by
    have h4 : (4 : ℝ) ≤ (4 / Real.log (Real.log 3)) * Real.log L₁ := by
      have hmul : (4 / Real.log (Real.log 3)) * Real.log (Real.log 3) ≤
          (4 / Real.log (Real.log 3)) * Real.log L₁ :=
        mul_le_mul_of_nonneg_left hlog3_le (by positivity)
      rwa [div_mul_cancel₀ 4 hlog3_pos.ne'] at hmul
    dsimp [L₂, κ₀]
    linarith
  let M : ℕ := ⌈200 * L₁ * L₂⌉₊
  have hM_ge_real : 200 * L₁ * L₂ ≤ (M : ℝ) := Nat.le_ceil _
  have h800_lt : (800 : ℝ) < 200 * L₁ * L₂ := by nlinarith
  have hM_gt_800 : 800 < M := Nat.lt_ceil.mpr h800_lt
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_lt_real : (M : ℝ) < 201 * L₁ * L₂ := by
    have hceil : (M : ℝ) < 200 * L₁ * L₂ + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM_lt : Real.log (M : ℝ) < 4 * L₂ := by
    have hlog201 : Real.log 201 < 2 * L₂ := by
      have h201 : (201 : ℝ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have h1 : Real.log 201 < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
        Real.log_lt_log (by positivity) h201
      rw [Real.log_pow] at h1
      push_cast at h1
      have hlog2 := Real.log_two_lt_d9
      linarith
    have hlogL₁_lt : Real.log L₁ < L₂ := by linarith
    have hlogL₂_lt : Real.log L₂ < L₂ := by
      have hexp := Real.add_one_le_exp (Real.log L₂)
      rw [Real.exp_log hL₂_pos] at hexp
      linarith
    calc
      Real.log (M : ℝ) < Real.log (201 * L₁ * L₂) :=
        Real.log_lt_log hM_pos_real hM_lt_real
      _ = Real.log (201 * L₁) + Real.log L₂ :=
        Real.log_mul (by positivity) hL₂_pos.ne'
      _ = Real.log 201 + Real.log L₁ + Real.log L₂ := by
        rw [Real.log_mul (by positivity) hL₁_pos.ne']
      _ < 2 * L₂ + L₂ + L₂ := by linarith
      _ = 4 * L₂ := by ring
  let P : Finset ℕ := (Nat.primesLE M).erase 2
  have hP_odd : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp2, hpLE⟩
    have hprime : p.Prime := Nat.prime_of_mem_primesLE hpLE
    have hge2 : 2 ≤ p := hprime.two_le
    exact ⟨hprime, by omega⟩
  let Q : ℕ := ∏ p ∈ P, p
  have h2_mem : 2 ∈ Nat.primesLE M :=
    Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have h3_mem : 3 ∈ P :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩⟩
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp ↦ by
    have := (hP_odd p hp).2
    omega
  have hQ_ge_3 : 3 ≤ Q :=
    Nat.le_of_dvd hQ_pos (Finset.dvd_prod_of_mem (fun p ↦ p) h3_mem)
  have hQ_pos_real : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hlogQ_pos : 0 < Real.log (Q : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hprimorial_eq : primorial M = 2 * Q := by
    rw [primorial_eq_prod_primesLE]
    exact (Finset.mul_prod_erase (Nat.primesLE M) (fun p ↦ p) h2_mem).symm
  have hlogQ_le : Real.log (Q : ℝ) ≤ 2 * Real.log 2 * (M : ℝ) := by
    have hQ_le_4pow : Q ≤ 4 ^ M := by
      have hprim := primorial_le_four_pow M
      omega
    have hQ_real : (Q : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast hQ_le_4pow
    calc
      Real.log (Q : ℝ) ≤ Real.log ((4 : ℝ) ^ M) := Real.log_le_log hQ_pos_real hQ_real
      _ = (M : ℝ) * Real.log 4 := Real.log_pow 4 M
      _ = 2 * Real.log 2 * (M : ℝ) := by rw [Real.log_four_eq]; ring
  have hcardP_nat : #P + 1 = Nat.primeCounting M := by
    have hpos : 1 ≤ #(Nat.primesLE M) := Finset.card_pos.mpr ⟨2, h2_mem⟩
    have herase : #P = #(Nat.primesLE M) - 1 := Finset.card_erase_of_mem h2_mem
    rw [Nat.primesLE_card_eq_primeCounting] at hpos herase
    omega
  have hpi_ge : (M : ℝ) * Real.log 2 / (4 * L₂) ≤ (Nat.primeCounting M : ℝ) := by
    have hcheb := Chebyshev.pi_ge_of_four_le (n := M) (by omega)
    have hlog2_nonneg : 0 ≤ (M : ℝ) * Real.log 2 := by
      have := Real.log_two_gt_d9
      positivity
    exact (div_le_div_of_nonneg_left hlog2_nonneg hlogM_pos hlogM_lt.le).trans hcheb
  have hB_ge : 50 * Real.log 2 * L₁ ≤ (M : ℝ) * Real.log 2 / (4 * L₂) := by
    have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L₂)]
    have hmul : (200 * L₁ * L₂) * Real.log 2 ≤ (M : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hM_ge_real hlog2_pos.le
    linarith
  have hL₂_ne : L₂ ≠ 0 := hL₂_pos.ne'
  have hdiv8 : (M : ℝ) * Real.log 2 / (8 * L₂) =
      ((M : ℝ) * Real.log 2 / (4 * L₂)) / 2 := by field_simp; ring
  have hcardP_ge_M : (M : ℝ) * Real.log 2 / (8 * L₂) ≤ (#P : ℝ) := by
    have hcast : (#P : ℝ) + 1 = (Nat.primeCounting M : ℝ) := by exact_mod_cast hcardP_nat
    have hlog2 := Real.log_two_gt_d9
    have hB2 : 2 ≤ (M : ℝ) * Real.log 2 / (4 * L₂) := by nlinarith
    linarith
  have hcardP_ge_L₁ : 25 * Real.log 2 * L₁ ≤ (#P : ℝ) := by linarith
  have hcardP_half_Q :
      Real.log (Q : ℝ) / (32 * κ₀ * Real.log L₁) ≤ (#P : ℝ) / 2 := by
    have hstep1 : Real.log (Q : ℝ) / (32 * L₂) ≤ (#P : ℝ) / 2 := by
      have hdiv : Real.log (Q : ℝ) / (32 * L₂) ≤ (2 * Real.log 2 * (M : ℝ)) / (32 * L₂) :=
        div_le_div_of_nonneg_right hlogQ_le (by positivity)
      have hring : (2 * Real.log 2 * (M : ℝ)) / (32 * L₂) =
          ((M : ℝ) * Real.log 2 / (8 * L₂)) / 2 := by field_simp; ring
      linarith
    have hstep2 :
        Real.log (Q : ℝ) / (32 * κ₀ * Real.log L₁) ≤ Real.log (Q : ℝ) / (32 * L₂) := by
      refine div_le_div_of_nonneg_left hlogQ_pos.le (by positivity) ?_
      linarith
    exact hstep2.trans hstep1
  rcases exists_modular_kakeya_block k hP_odd with
    ⟨Y₀, hY₀_lt, hY₀_ap, hY₀_card⟩
  refine ⟨Q, hQ_ge_3, Y₀, hY₀_lt, hY₀_ap, ?_⟩
  have hlog23 : Real.log (2 / 3 : ℝ) ≤ -(2 / 5 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hfirst_half : 2 * L₁ + ((#P : ℝ) / 2) * Real.log (2 / 3 : ℝ) ≤ 0 := by
    have h5 : 5 * L₁ ≤ (#P : ℝ) / 2 := by
      have := Real.log_two_gt_d9
      nlinarith
    have hmul1 : ((#P : ℝ) / 2) * Real.log (2 / 3 : ℝ) ≤ ((#P : ℝ) / 2) * (-(2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog23 (by positivity)
    linarith
  have hsecond_half :
      ((#P : ℝ) / 2) * Real.log (2 / 3 : ℝ) ≤
        -(kakeyaModConst / Real.log L₁) * Real.log (Q : ℝ) := by
    have hmul1 : ((#P : ℝ) / 2) * Real.log (2 / 3 : ℝ) ≤ -(2 / 5 : ℝ) * ((#P : ℝ) / 2) := by
      have h := mul_le_mul_of_nonneg_left hlog23 (by positivity : (0 : ℝ) ≤ (#P : ℝ) / 2)
      linarith
    have hmul2 :
        (kakeyaModConst / Real.log L₁) * Real.log (Q : ℝ) ≤ (2 / 5 : ℝ) * ((#P : ℝ) / 2) := by
      have h80 : (2 / 5 : ℝ) * (Real.log (Q : ℝ) / (32 * κ₀ * Real.log L₁)) ≤
          (2 / 5 : ℝ) * ((#P : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hcardP_half_Q (by positivity)
      have heq : (kakeyaModConst / Real.log L₁) * Real.log (Q : ℝ) =
          (2 / 5 : ℝ) * (Real.log (Q : ℝ) / (32 * κ₀ * Real.log L₁)) := by
        have hκ₀_ne : κ₀ ≠ 0 := hκ₀_pos.ne'
        have hlogL₁_ne : Real.log L₁ ≠ 0 := hlogL₁_pos.ne'
        have hlog3_ne : Real.log (Real.log 3) ≠ 0 := hlog3_pos.ne'
        dsimp [kakeyaModConst, κ₀]
        field_simp
        ring
      exact heq.le.trans h80
    linarith
  have hrhs_pos : 0 < (k : ℝ) ^ 2 * (2 / 3 : ℝ) ^ #P * (Q : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    positivity
  have hlog_rhs :
      Real.log ((k : ℝ) ^ 2 * (2 / 3 : ℝ) ^ #P * (Q : ℝ)) ≤
        Real.log (Q : ℝ) * (1 - kakeyaModConst / Real.log L₁) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [Real.log_mul (by positivity) hQ_pos_real.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    change (2 : ℝ) * L₁ + (#P : ℝ) * Real.log (2 / 3 : ℝ) + Real.log (Q : ℝ) ≤
      Real.log (Q : ℝ) * (1 - kakeyaModConst / Real.log L₁)
    linarith
  have hexp_le :
      (k : ℝ) ^ 2 * (2 / 3 : ℝ) ^ #P * (Q : ℝ) ≤
        (Q : ℝ) ^ (1 - kakeyaModConst / Real.log L₁) := by
    rw [← Real.exp_log hrhs_pos, Real.rpow_def_of_pos hQ_pos_real]
    exact Real.exp_le_exp.mpr hlog_rhs
  exact hY₀_card.trans hexp_le

/-! ### Step D: Base-$Q$ digit expansion and Arithmetic Kakeya theorems -/

private lemma mod_mul_eq_mod_add_div_mod_mul (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    a % (b * c) = a % b + ((a / b) % c) * b := by
  have ha : a = (a % b + ((a / b) % c) * b) + (b * c) * ((a / b) / c) := by
    calc
      a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
      _ = b * (c * ((a / b) / c) + (a / b) % c) + a % b := by
        rw [Nat.div_add_mod (a / b) c]
      _ = (a % b + ((a / b) % c) * b) + (b * c) * ((a / b) / c) := by ring
  have hr₁ : a % b < b := Nat.mod_lt a hb
  have hr₂ : (a / b) % c < c := Nat.mod_lt (a / b) hc
  have hlt : a % b + ((a / b) % c) * b < b * c := by
    calc
      a % b + ((a / b) % c) * b < b + ((a / b) % c) * b := by omega
      _ = (1 + (a / b) % c) * b := by ring
      _ ≤ c * b := Nat.mul_le_mul_right b (by omega)
      _ = b * c := by ring
  calc
    a % (b * c) =
        ((a % b + ((a / b) % c) * b) + (b * c) * ((a / b) / c)) % (b * c) := by
      rw [← ha]
    _ = (a % b + ((a / b) % c) * b) % (b * c) := Nat.add_mul_mod_self_left _ _ _
    _ = a % b + ((a / b) % c) * b := Nat.mod_eq_of_lt hlt

private lemma sum_base_digits_eq_mod_pow (Q d : ℕ) (hQ : 0 < Q) :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, ((d / Q ^ i) % Q) * Q ^ i = d % Q ^ m
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_base_digits_eq_mod_pow Q d hQ m, pow_succ]
    exact (mod_mul_eq_mod_add_div_mod_mul d (Q ^ m) Q (pow_pos hQ m) hQ).symm

private lemma sum_fin_mul_pow_le {Q B : ℕ} (hQ : 2 ≤ Q) :
    ∀ {m : ℕ} (y : Fin m → ℕ), (∀ l : Fin m, y l ≤ B) →
      ∑ l : Fin m, y l * Q ^ l.val ≤ B * Q ^ m
  | 0, _, _ => by simp
  | m + 1, y, hy => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ l : Fin m, y l.castSucc * Q ^ l.val ≤ B * Q ^ m :=
      sum_fin_mul_pow_le hQ (fun l ↦ y l.castSucc) (fun l ↦ hy l.castSucc)
    have h2 : y (Fin.last m) * Q ^ m ≤ B * Q ^ m :=
      Nat.mul_le_mul_right (Q ^ m) (hy (Fin.last m))
    calc
      (∑ l : Fin m, y l.castSucc * Q ^ l.val) + y (Fin.last m) * Q ^ m
        ≤ B * Q ^ m + B * Q ^ m := Nat.add_le_add h1 h2
      _ = (B * Q ^ m) * 2 := by ring
      _ ≤ (B * Q ^ m) * Q := Nat.mul_le_mul_left (B * Q ^ m) hQ
      _ = B * Q ^ (m + 1) := by rw [pow_succ]; ring

/-- Explicit integer-constant form of the Green–Ruzsa arithmetic Kakeya construction: there exists
an absolute constant $0 < c \le \frac{1}{2} \log \log 3$ such that for every $k \ge 3$, there exist
integers $C \ge 1$ and $n_0 \ge 1$ such that for every $n \ge n_0$, some $Y \subseteq [1, C n]$ of
size $|Y| \le n^{1 - c / \log \log k}$ contains a $k$-term arithmetic progression of common
difference $d$ for every $d \in [1, n]$. -/
theorem green_ruzsa_arithmetic_kakeya_explicit :
    ∃ c : ℝ, 0 < c ∧ c ≤ Real.log (Real.log 3) / 2 ∧
      ∀ {k : ℕ}, 3 ≤ k →
        ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
          ∃ Y : Finset ℕ,
            Y ⊆ Finset.Icc 1 (C * n) ∧
            (#Y : ℝ) ≤ (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) ∧
            ∀ d ∈ Finset.Icc 1 n, ∃ a : ℕ, arithProgFinset k a d ⊆ Y := by
  have hlog3_pos : 0 < Real.log (Real.log 3) := log_log_pos_of_three_le (le_refl 3)
  let c : ℝ := min (kakeyaModConst / 2) (Real.log (Real.log 3) / 4)
  have hc_pos : 0 < c := lt_min (half_pos kakeyaModConst_pos) (by positivity)
  have hc_le : c ≤ Real.log (Real.log 3) / 2 :=
    (min_le_right _ _).trans (by linarith)
  refine ⟨c, hc_pos, hc_le, ?_⟩
  intro k hk
  rcases exists_chebyshev_kakeya_block hk with ⟨Q, hQ3, Y₀, hY₀_lt, hY₀_ap, hY₀_card⟩
  have hQ_pos : 0 < Q := by omega
  have hQ_gt1 : 1 < Q := by omega
  have hQ_one_le : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  let loglogk : ℝ := Real.log (Real.log (k : ℝ))
  have hllk_pos : 0 < loglogk := log_log_pos_of_three_le hk
  have hllk_ge3 : Real.log (Real.log 3) ≤ loglogk := log_log_mono_of_three_le (le_refl 3) hk
  let η : ℝ := c / loglogk
  have hη_pos : 0 < η := div_pos hc_pos hllk_pos
  let α : ℝ := 1 - 2 * η
  have h2c_le_c1 : 2 * c ≤ kakeyaModConst := by
    have := min_le_left (kakeyaModConst / 2) (Real.log (Real.log 3) / 4)
    change c ≤ kakeyaModConst / 2 at this
    linarith
  have hα_ge : 1 - kakeyaModConst / loglogk ≤ α := by
    have hdiv : 2 * c / loglogk ≤ kakeyaModConst / loglogk :=
      div_le_div_of_nonneg_right h2c_le_c1 hllk_pos.le
    rw [mul_div_assoc] at hdiv
    dsimp [α, η]
    linarith
  have hα_nonneg : 0 ≤ α := by
    have hc4 : 2 * c ≤ Real.log (Real.log 3) / 2 := by
      have := min_le_right (kakeyaModConst / 2) (Real.log (Real.log 3) / 4)
      change c ≤ Real.log (Real.log 3) / 4 at this
      linarith
    have h2c_le_llk : 2 * c ≤ loglogk := by linarith
    have hdiv : 2 * η ≤ 1 := by
      dsimp [η]
      rw [← mul_div_assoc, div_le_one hllk_pos]
      exact h2c_le_llk
    linarith
  have hα_le_one : α ≤ 1 := by
    dsimp [α]
    linarith
  have hY₀_α : (#Y₀ : ℝ) ≤ (Q : ℝ) ^ α :=
    hY₀_card.trans (Real.rpow_le_rpow_of_exponent_le hQ_one_le hα_ge)
  let C : ℕ := k * Q ^ 2 + 1
  let n₀ : ℕ := max 1 ⌈(Q : ℝ) ^ (1 / η)⌉₊
  refine ⟨C, by omega, n₀, le_max_left _ _, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_ne : n ≠ 0 := by omega
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ_le_n_rpow : (Q : ℝ) ≤ (n : ℝ) ^ η := by
    have hceil : (Q : ℝ) ^ (1 / η) ≤ (n : ℝ) := by
      have h1 : (Q : ℝ) ^ (1 / η) ≤ (⌈(Q : ℝ) ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(Q : ℝ) ^ (1 / η)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right 1 _).trans hn
      exact h1.trans h2
    have hrpow := Real.rpow_le_rpow (by positivity) hceil hη_pos.le
    rw [← Real.rpow_mul (Nat.cast_nonneg Q), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at hrpow
    exact hrpow
  let m : ℕ := Nat.log Q n
  let L : ℕ := m + 1
  have hpow_le_n : Q ^ m ≤ n := Nat.pow_log_le_self Q hn_ne
  have hn_lt_pow : n < Q ^ L :=
    (Nat.log_lt_iff_lt_pow hQ_gt1 hn_ne).mp (Nat.lt_succ_self m)
  let Y : Finset ℕ :=
    (Fintype.piFinset (fun _ : Fin L ↦ Y₀)).image (fun y ↦ 1 + ∑ l : Fin L, y l * Q ^ l.val)
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hy_le : ∀ l : Fin L, y l ≤ k * Q := fun l ↦
      le_of_lt (hY₀_lt (y l) (Fintype.mem_piFinset.mp hy l))
    have hsum_le : ∑ l : Fin L, y l * Q ^ l.val ≤ (k * Q) * Q ^ L :=
      sum_fin_mul_pow_le (by omega) y hy_le
    have h1_le_pow : 1 ≤ Q ^ m := Nat.one_le_pow m Q hQ_pos
    have hz_le : 1 + ∑ l : Fin L, y l * Q ^ l.val ≤ C * n := by
      calc
        1 + ∑ l : Fin L, y l * Q ^ l.val ≤ 1 + (k * Q) * Q ^ (m + 1) :=
          Nat.add_le_add_left hsum_le 1
        _ = 1 + (k * Q ^ 2) * Q ^ m := by ring
        _ ≤ Q ^ m + (k * Q ^ 2) * Q ^ m := Nat.add_le_add_right h1_le_pow _
        _ = C * Q ^ m := by dsimp [C]; ring
        _ ≤ C * n := Nat.mul_le_mul_left C hpow_le_n
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right 1 _, hz_le⟩
  · have hY_nat : #Y ≤ #Y₀ ^ L :=
      Finset.card_image_le.trans (Fintype.card_piFinset_const Y₀ L).le
    have hY_real : (#Y : ℝ) ≤ (#Y₀ : ℝ) ^ L := by exact_mod_cast hY_nat
    have hQm_α : ((Q : ℝ) ^ α) ^ m ≤ (n : ℝ) ^ α := by
      have heq : ((Q : ℝ) ^ α) ^ m = ((Q ^ m : ℕ) : ℝ) ^ α := by
        rw [← Real.rpow_natCast ((Q : ℝ) ^ α) m, ← Real.rpow_mul (Nat.cast_nonneg Q),
          mul_comm α (m : ℝ), Real.rpow_mul (Nat.cast_nonneg Q), Real.rpow_natCast]
        push_cast
        rfl
      rw [heq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpow_le_n) hα_nonneg
    have hQ_α_le_n : (Q : ℝ) ^ α ≤ (n : ℝ) ^ η := by
      have h1 : (Q : ℝ) ^ α ≤ (Q : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hQ_one_le hα_le_one
      exact h1.trans hQ_le_n_rpow
    calc
      (#Y : ℝ) ≤ (#Y₀ : ℝ) ^ L := hY_real
      _ ≤ ((Q : ℝ) ^ α) ^ L := pow_le_pow_left₀ (Nat.cast_nonneg _) hY₀_α L
      _ = ((Q : ℝ) ^ α) ^ m * (Q : ℝ) ^ α := pow_succ _ m
      _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ η :=
        mul_le_mul hQm_α hQ_α_le_n (by positivity) (by positivity)
      _ = (n : ℝ) ^ (α + η) := (Real.rpow_add hn_pos_real α η).symm
      _ = (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) := by
        congr 1
        dsimp [α, η, loglogk]
        ring
  · intro d hd
    have hd_le_n : d ≤ n := (Finset.mem_Icc.mp hd).2
    have hd_lt_pow : d < Q ^ L := lt_of_le_of_lt hd_le_n hn_lt_pow
    let digit : Fin L → ℕ := fun l ↦ (d / Q ^ l.val) % Q
    have hdigit_sum : ∑ l : Fin L, digit l * Q ^ l.val = d := by
      dsimp [digit]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((d / Q ^ i) % Q) * Q ^ i) L,
        sum_base_digits_eq_mod_pow Q d hQ_pos L, Nat.mod_eq_of_lt hd_lt_pow]
    let a : ℕ := 1 + ∑ l : Fin L, ((digit l ^ 2) % Q) * Q ^ l.val
    refine ⟨a, arithProgFinset_subset_iff.mpr fun j hj ↦ ?_⟩
    refine Finset.mem_image.mpr ⟨fun l ↦ (digit l ^ 2) % Q + j * digit l, ?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun l ↦ hY₀_ap (digit l) (Nat.mod_lt _ hQ_pos) j hj
    · dsimp [a]
      rw [← hdigit_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring

/-- Difference-finset corollary of `green_ruzsa_arithmetic_kakeya_explicit`: every $d \in [1, n]$
lies in `arithProgDiffFinset k Y`. -/
theorem green_ruzsa_arithmetic_kakeya_explicit_diffFinset :
    ∃ c : ℝ, 0 < c ∧ c ≤ Real.log (Real.log 3) / 2 ∧
      ∀ {k : ℕ}, 3 ≤ k →
        ∃ C : ℕ, 1 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
          ∃ Y : Finset ℕ,
            Y ⊆ Finset.Icc 1 (C * n) ∧
            (#Y : ℝ) ≤ (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) ∧
            ∀ d ∈ Finset.Icc 1 n, d ∈ arithProgDiffFinset k Y := by
  rcases green_ruzsa_arithmetic_kakeya_explicit with ⟨c, hc_pos, hc_le, hmain⟩
  refine ⟨c, hc_pos, hc_le, fun {k} hk ↦ ?_⟩
  rcases hmain hk with ⟨C, hC, n₀, hn₀, hn⟩
  refine ⟨C, hC, n₀, hn₀, fun {n} hnn₀ ↦ ?_⟩
  rcases hn hnn₀ with ⟨Y, hY_sub, hY_card, hY_ap⟩
  refine ⟨Y, hY_sub, hY_card, fun d hd ↦ ?_⟩
  have hd_pos : 0 < d := by
    have := (Finset.mem_Icc.mp hd).1
    omega
  exact (mem_arithProgDiffFinset_iff_of_two_le (by omega : 2 ≤ k)).mpr ⟨hd_pos, hY_ap d hd⟩

/-- Green–Ruzsa arithmetic Kakeya construction: there exists an absolute constant $c > 0$ such
that for every $k \ge 3$, there exist $C > 0$ and $n_0 \ge 1$ such that for all $n \ge n_0$,
there exists $Y \subseteq [1, \lfloor C n \rfloor]$ of cardinality at most
$n^{1 - c / \log \log k}$ containing a $k$-term arithmetic progression of common difference $d$
for every $d \in [1, n]$. -/
theorem green_ruzsa_arithmetic_kakeya :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, 3 ≤ k →
        ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
          ∃ Y : Finset ℕ,
            Y ⊆ Finset.Icc 1 ⌊C * (n : ℝ)⌋₊ ∧
            (#Y : ℝ) ≤ (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) ∧
            ∀ d ∈ Finset.Icc 1 n, ∃ a : ℕ, arithProgFinset k a d ⊆ Y := by
  rcases green_ruzsa_arithmetic_kakeya_explicit with ⟨c, hc_pos, _, hmain⟩
  refine ⟨c, hc_pos, fun {k} hk ↦ ?_⟩
  rcases hmain hk with ⟨C, hC, n₀, hn₀, hn⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, n₀, hn₀, fun {n} hnn₀ ↦ ?_⟩
  rcases hn hnn₀ with ⟨Y, hY_sub, hY_card, hY_ap⟩
  have hfloor : ⌊(C : ℝ) * (n : ℝ)⌋₊ = C * n := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  exact ⟨Y, hfloor.symm ▸ hY_sub, hY_card, hY_ap⟩

/-- Difference-finset reformulation of `green_ruzsa_arithmetic_kakeya` using
`arithProgDiffFinset k Y`. -/
theorem green_ruzsa_arithmetic_kakeya_diffFinset :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, 3 ≤ k →
        ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
          ∃ Y : Finset ℕ,
            Y ⊆ Finset.Icc 1 ⌊C * (n : ℝ)⌋₊ ∧
            (#Y : ℝ) ≤ (n : ℝ) ^ (1 - c / Real.log (Real.log (k : ℝ))) ∧
            ∀ d ∈ Finset.Icc 1 n, d ∈ arithProgDiffFinset k Y := by
  rcases green_ruzsa_arithmetic_kakeya with ⟨c, hc_pos, hmain⟩
  refine ⟨c, hc_pos, fun {k} hk ↦ ?_⟩
  rcases hmain hk with ⟨C, hC, n₀, hn₀, hn⟩
  refine ⟨C, hC, n₀, hn₀, fun {n} hnn₀ ↦ ?_⟩
  rcases hn hnn₀ with ⟨Y, hY_sub, hY_card, hY_ap⟩
  refine ⟨Y, hY_sub, hY_card, fun d hd ↦ ?_⟩
  have hd_pos : 0 < d := by
    have := (Finset.mem_Icc.mp hd).1
    omega
  exact (mem_arithProgDiffFinset_iff_of_two_le (by omega : 2 ≤ k)).mpr ⟨hd_pos, hY_ap d hd⟩

end Papers.arxiv_2610_18859

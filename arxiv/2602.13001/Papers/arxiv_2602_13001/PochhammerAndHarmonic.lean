module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, He-Xia Ni, "A supercongruence
   related to Whipple's ${}_5F_4$ formula and Dwork's dash operation", arXiv:2602.13001,
   https://arxiv.org/abs/2602.13001. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Supercongruence.Wolstenholme
public import Papers.arxiv_2602_13001.DworkDash

/-!
# $p$-adic Pochhammer Reductions and Quadratic Harmonic Congruences

Formalization of Section 2 Pochhammer reductions (Lemmas 2.4–2.5, together with the counterexample
and sharp repair for Lemma 2.4) and Section 3 harmonic-sum congruences (Equation (3.1), Lemma 3.1,
and Lemma 3.2) from Chen Wang and He-Xia Ni, *A supercongruence related to Whipple's ${}_5F_4$
formula and Dwork's dash operation* (`arXiv:2602.13001`).

## Main declarations

* `Papers.arxiv_2602_13001.padicPochhammer`, `Papers.arxiv_2602_13001.moritaGammaRatio`:
  rising Pochhammer symbol $(x)_n$ on $\mathbb{Z}_p$ and unit ratio $\Gamma_p(a)/\Gamma_p(b)$.
* `Papers.arxiv_2602_13001.pochhammer_prime_pow_eq_moritaGamma_prod`,
  `Papers.arxiv_2602_13001.not_unrepaired_pochreduce`: sharp repaired Lemma 2.4 expressing
  $(x)_{p^r}$ in terms of Morita's $p$-adic Gamma function at $x^{*_j}$, together with the
  counterexample at $(p, x, r) = (3, 2, 2)$ to the unshifted-argument formula in the source.
* `Papers.arxiv_2602_13001.half_add_pochhammer_div_modEq`: Lemma 2.5 evaluating
  $(\frac{1}{2} + \alpha)_l / (\frac{1}{2} + \alpha + p^r)_l \pmod p$ for $0 \le l < a$.
* `Papers.arxiv_2602_13001.quadraticHarmonic_prime_modEq_zero`,
  `Papers.arxiv_2602_13001.prime_pow_sq_mul_quadraticHarmonic_modEq_zero`: Equation (3.1) and
  Lemma 3.1 ($p^{2r} H_{p^r - 1}^{(2)} \equiv p^{2r} H_{(p^r - 1)/2}^{(2)} \equiv 0 \pmod{p^3}$).
* `Papers.arxiv_2602_13001.harmonic_dash_reduce_one`,
  `Papers.arxiv_2602_13001.harmonic_dash_reduce_two`: Lemma 3.2 (Equations (3.3) and (3.4)).

## Source correspondence

- `WangNi-dashcon.tex` (`arXiv:2602.13001`):
  - Section 2, Lemma 2.4: `pochhammer_prime_pow_eq_moritaGamma_prod`,
    `not_unrepaired_pochreduce`.
  - Section 2, Lemma 2.5: `half_add_pochhammer_div_modEq`.
  - Section 3, Equation (3.1): `quadraticHarmonic_prime_modEq_zero`.
  - Section 3, Lemma 3.1:
    `prime_pow_sq_mul_quadraticHarmonic_modEq_zero`.
  - Section 3, Lemma 3.2: `harmonic_dash_reduce_one`,
    `harmonic_dash_reduce_two`.

## Formalization Notes

- Lemma 2.4 states
  $(x)_{p^r} = (-1)^r x^{*_r} \prod_{j=1}^r p^{p^{j-1}} \frac{\Gamma_p(x + p^j)}{\Gamma_p(x)}$
  for any odd prime $p$, $x \in \mathbb{Z}_p$, and $r \ge 1$. At $p = 3$, $x = 2$, $r = 2$,
  $(2)_9 = 3628800 \ne 14515200$, because applying the single-step reduction to $x^*$ shifts the
  $\Gamma_p$-argument from $x$ to $x^*$. The repaired identity evaluates the factors at $x^{*_j}$
  for $0 \le j \le r - 1$.
-/

public section

namespace Papers.arxiv_2602_13001

/-! ### Rising Pochhammer Symbol on `ℤ_[p]` and Lemma 2.4 -/

/-- Rising Pochhammer symbol $(x)_n = x(x + 1)\cdots(x + n - 1)$ on $p$-adic integers
$x \in \mathbb{Z}_p$. -/
@[expose] noncomputable def padicPochhammer (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) : ℤ_[p] :=
  (ascPochhammer ℤ_[p] n).eval x

/-- Definitional unfolding of `padicPochhammer`. -/
theorem padicPochhammer_def (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    padicPochhammer p x n = (ascPochhammer ℤ_[p] n).eval x :=
  rfl

/-- `padicPochhammer p x 0 = 1`. -/
@[simp, grind =]
theorem padicPochhammer_zero (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    padicPochhammer p x 0 = 1 := by
  simp [padicPochhammer]

/-- Step recurrence `padicPochhammer p x (n + 1) = padicPochhammer p x n * (x + n)`. -/
theorem padicPochhammer_succ (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    padicPochhammer p x (n + 1) = padicPochhammer p x n * (x + (n : ℤ_[p])) := by
  rw [padicPochhammer, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, ← padicPochhammer]

/-- Product representation `padicPochhammer p x n = ∏ j ∈ Finset.range n, (x + j)`. -/
theorem padicPochhammer_eq_prod_range (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    padicPochhammer p x n = ∏ j ∈ Finset.range n, (x + (j : ℤ_[p])) := by
  induction n with
  | zero => simp
  | succ n ih => rw [padicPochhammer_succ, ih, Finset.prod_range_succ]

/-- `PadicInt.ofRat p` sends `NumberTheory.ratPochhammer q n` to `padicPochhammer p (ofRat p q) n`
when $p \nmid q.\mathrm{den}$. -/
theorem ofRat_ratPochhammer (p : ℕ) [hp : Fact p.Prime] {q : ℚ} (hq : ¬ p ∣ q.den) (n : ℕ) :
    PadicInt.ofRat p (NumberTheory.ratPochhammer q n) =
      padicPochhammer p (PadicInt.ofRat p q) n := by
  have hint : Rat.IsModIntegral p q := (hp.out.coprime_iff_not_dvd.mpr hq).symm
  induction n with
  | zero =>
    rw [NumberTheory.ratPochhammer_zero, padicPochhammer_zero, PadicInt.ofRat_one]
  | succ n ih =>
    have hpoch_int : Rat.IsModIntegral p (NumberTheory.ratPochhammer q n) := by
      rw [NumberTheory.ratPochhammer_eq_prod_range]
      exact Rat.isModIntegral_prod _ _ fun j _ ↦ hint.add (Rat.isModIntegral_natCast p j)
    have hterm_int : Rat.IsModIntegral p (q + (n : ℚ)) :=
      hint.add (Rat.isModIntegral_natCast p n)
    have hpoch_den : ¬ p ∣ (NumberTheory.ratPochhammer q n).den :=
      fun hd ↦ hp.out.not_dvd_one (hpoch_int.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    have hterm_den : ¬ p ∣ (q + (n : ℚ)).den :=
      fun hd ↦ hp.out.not_dvd_one (hterm_int.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    rw [NumberTheory.ratPochhammer_succ, padicPochhammer_succ,
      PadicInt.ofRat_mul hpoch_den hterm_den, ih,
      PadicInt.ofRat_add hq (by simpa using hp.out.ne_one),
      PadicInt.ofRat_natCast]

/-- Unit ratio $\Gamma_p(a) / \Gamma_p(b)$ in $\mathbb{Z}_p$ using `PadicInt.isUnit_moritaGamma`. -/
@[expose] noncomputable def moritaGammaRatio (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) : ℤ_[p] :=
  PadicInt.moritaGamma a * ↑((PadicInt.isUnit_moritaGamma b).unit⁻¹)

/-- Definitional unfolding of `moritaGammaRatio`. -/
theorem moritaGammaRatio_def (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    moritaGammaRatio p a b =
      PadicInt.moritaGamma a * ↑((PadicInt.isUnit_moritaGamma b).unit⁻¹) :=
  rfl

/-- Clearing the denominator of `moritaGammaRatio p a b`:
`moritaGammaRatio p a b * moritaGamma b = moritaGamma a`. -/
@[simp]
theorem moritaGammaRatio_mul_right (p : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    moritaGammaRatio p a b * PadicInt.moritaGamma b = PadicInt.moritaGamma a := by
  rw [moritaGammaRatio_def, mul_assoc]
  have hinv : (↑((PadicInt.isUnit_moritaGamma b).unit⁻¹) : ℤ_[p]) *
      PadicInt.moritaGamma b = 1 := by
    calc (↑((PadicInt.isUnit_moritaGamma b).unit⁻¹) : ℤ_[p]) *
          PadicInt.moritaGamma b
        = ↑((PadicInt.isUnit_moritaGamma b).unit⁻¹ *
            (PadicInt.isUnit_moritaGamma b).unit) := by
            rw [Units.val_mul, IsUnit.unit_spec]
      _ = 1 := by rw [inv_mul_cancel, Units.val_one]
  rw [hinv, mul_one]

/-- Cancellation of common unit factor `moritaGamma b` on the right in `ℤ_[p]`. -/
private lemma mul_moritaGamma_cancel {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) {u v : ℤ_[p]}
    (h : u * PadicInt.moritaGamma b = v * PadicInt.moritaGamma b) : u = v :=
  (PadicInt.isUnit_moritaGamma b).mul_right_cancel h

/-- Telescoping Morita's functional equation across $N$ steps:
$$\Gamma_p(x + N) = (-1)^N \left(\prod_{i < N,\, p \nmid (x + i)} (x + i)\right) \Gamma_p(x).$$ -/
private lemma moritaGamma_add_natCast_eq_prod {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p]) (N : ℕ)
    [DecidablePred (fun i : ℕ ↦ ¬ (p : ℤ_[p]) ∣ x + (i : ℤ_[p]))] :
    PadicInt.moritaGamma (x + (N : ℤ_[p])) =
      (-1 : ℤ_[p]) ^ N *
        (∏ i ∈ (Finset.range N).filter (fun i : ℕ ↦ ¬ (p : ℤ_[p]) ∣ x + (i : ℤ_[p])),
          (x + (i : ℤ_[p]))) *
        PadicInt.moritaGamma x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, ← add_assoc]
    by_cases hdvd : (p : ℤ_[p]) ∣ x + (N : ℤ_[p])
    · rw [PadicInt.moritaGamma_add_one_of_dvd hdvd, ih, Finset.range_add_one,
        Finset.filter_insert, pow_succ']
      split_ifs
      ring
    · have hisUnit : IsUnit (x + (N : ℤ_[p])) := by
        have hnot_lt : ¬ ‖x + (N : ℤ_[p])‖ < 1 := fun hlt ↦
          hdvd ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
        exact PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt))
      rw [PadicInt.moritaGamma_add_one_of_isUnit hisUnit, ih, Finset.range_add_one,
        Finset.filter_insert, pow_succ']
      split_ifs
      rw [Finset.prod_insert (by simp)]
      ring

/-- Characterization of `(p : ℤ_[p]) ∣ x + (i : ℤ_[p])` for `i < p ^ (k + 1)` in terms of
`a₀ = (-x).appr 1`: it holds if and only if `∃ m < p ^ k, i = a₀ + p * m`. -/
private lemma dvd_add_natCast_iff_exists_mul {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p])
    (k i : ℕ) (hi : i < p ^ (k + 1)) :
    (p : ℤ_[p]) ∣ x + (i : ℤ_[p]) ↔
      ∃ m ∈ Finset.range (p ^ k), i = (-x).appr 1 + p * m := by
  set a₀ : ℕ := (-x).appr 1
  have ha₀_lt : a₀ < p := by simpa [a₀] using (-x).appr_lt 1
  have hdvd_a₀ : (p : ℤ_[p]) ∣ x + (a₀ : ℤ_[p]) := by
    have h1 : (p : ℤ_[p]) ∣ (-x) - (a₀ : ℤ_[p]) := by
      simpa [a₀] using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (-x))
    have heq : x + (a₀ : ℤ_[p]) = -((-x) - (a₀ : ℤ_[p])) := by ring
    rw [heq]
    exact dvd_neg.mpr h1
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  · have hdiff_dvd : (p : ℤ_[p]) ∣ (((i : ℤ) - (a₀ : ℤ) : ℤ) : ℤ_[p]) := by
      have heq : (((i : ℤ) - (a₀ : ℤ) : ℤ) : ℤ_[p]) =
          (x + (i : ℤ_[p])) - (x + (a₀ : ℤ_[p])) := by push_cast; ring
      rw [heq]
      exact dvd_sub hdvd hdvd_a₀
    have hzdvd : ((p ^ 1 : ℕ) : ℤ) ∣ (i : ℤ) - (a₀ : ℤ) :=
      (PadicInt.pow_p_dvd_int_iff 1 _).mp (by simpa using hdiff_dvd)
    rw [pow_one] at hzdvd
    obtain ⟨q, hq⟩ := hzdvd
    have hq_nonneg : 0 ≤ q := by
      by_contra hneg
      have h1 : (p : ℤ) * (q + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have h2 : (p : ℤ) * (q + 1) = (p : ℤ) * q + (p : ℤ) := by ring
      omega
    set m : ℕ := q.toNat
    have hm_eq : (m : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
    rw [← hm_eq] at hq
    have hi_eq : i = a₀ + p * m := by
      have hz : (i : ℤ) = (a₀ : ℤ) + (p : ℤ) * (m : ℤ) := by linarith
      exact_mod_cast hz
    have hm_lt : m < p ^ k := by
      have hmul : p * m < p * p ^ k := by
        rw [← pow_succ']
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact ⟨m, Finset.mem_range.mpr hm_lt, hi_eq⟩
  · rintro ⟨m, _, rfl⟩
    have heq : x + ((a₀ + p * m : ℕ) : ℤ_[p]) =
        (x + (a₀ : ℤ_[p])) + (p : ℤ_[p]) * (m : ℤ_[p]) := by push_cast; ring
    rw [heq]
    exact dvd_add hdvd_a₀ (dvd_mul_right _ _)

/-- Single-step reduction of `(x)_{p^{k+1}}` for an odd prime $p$ and $x \in \mathbb{Z}_p$:
$$(x)_{p^{k+1}} = -(x^*)_{p^k} \, p^{p^k} \frac{\Gamma_p(x + p^{k+1})}{\Gamma_p(x)}.$$ -/
theorem pochhammer_prime_pow_succ_step {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (x : ℤ_[p]) (k : ℕ) :
    padicPochhammer p x (p ^ (k + 1)) =
      -(padicPochhammer p (dworkDash p x) (p ^ k)) *
        (p : ℤ_[p]) ^ (p ^ k) *
        moritaGammaRatio p (x + (p : ℤ_[p]) ^ (k + 1)) x := by
  classical
  apply mul_moritaGamma_cancel x
  rw [mul_assoc, moritaGammaRatio_mul_right]
  have hodd : Odd p := hp.out.eq_two_or_odd'.resolve_left hp2
  have hodd_pow : Odd (p ^ (k + 1)) := hodd.pow
  rw [padicPochhammer_eq_prod_range,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (p ^ (k + 1)))
      (fun i : ℕ ↦ (p : ℤ_[p]) ∣ x + (i : ℤ_[p]))]
  set S₀ := (Finset.range (p ^ (k + 1))).filter (fun i : ℕ ↦ (p : ℤ_[p]) ∣ x + (i : ℤ_[p]))
  set S₁ := (Finset.range (p ^ (k + 1))).filter (fun i : ℕ ↦ ¬ (p : ℤ_[p]) ∣ x + (i : ℤ_[p]))
  set a₀ : ℕ := (-x).appr 1
  have ha₀_lt : a₀ < p := by simpa [a₀] using (-x).appr_lt 1
  have hS₀_prod : ∏ i ∈ S₀, (x + (i : ℤ_[p])) =
      padicPochhammer p (dworkDash p x) (p ^ k) * (p : ℤ_[p]) ^ (p ^ k) := by
    have hbij : ∏ m ∈ Finset.range (p ^ k), (x + ((a₀ + p * m : ℕ) : ℤ_[p])) =
        ∏ i ∈ S₀, (x + (i : ℤ_[p])) := by
      refine Finset.prod_nbij (fun m ↦ a₀ + p * m) ?_ ?_ ?_ ?_
      · intro m hm
        have hm_lt : m < p ^ k := Finset.mem_range.mp hm
        have hlt : a₀ + p * m < p ^ (k + 1) := by
          have : p * m + p ≤ p * p ^ k := by
            have : m + 1 ≤ p ^ k := hm_lt
            nlinarith
          rw [pow_succ']
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
          (dvd_add_natCast_iff_exists_mul x k _ hlt).mpr ⟨m, hm, rfl⟩⟩
      · intro m₁ _ m₂ _ h
        dsimp only at h
        have : p * m₁ = p * m₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨m, hm, rfl⟩ := (dvd_add_natCast_iff_exists_mul x k i hi.1).mp hi.2
        exact ⟨m, hm, rfl⟩
      · intro _ _; rfl
    rw [← hbij, padicPochhammer_eq_prod_range,
      show (p : ℤ_[p]) ^ (p ^ k) = ∏ _m ∈ Finset.range (p ^ k), (p : ℤ_[p]) by
        rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hterm : x + ((a₀ + p * m : ℕ) : ℤ_[p]) =
        (dworkDash p x + (m : ℤ_[p])) * (p : ℤ_[p]) := by
      calc x + ((a₀ + p * m : ℕ) : ℤ_[p])
          = (x + (a₀ : ℤ_[p])) + (p : ℤ_[p]) * (m : ℤ_[p]) := by push_cast; ring
        _ = (p : ℤ_[p]) * dworkDash p x + (p : ℤ_[p]) * (m : ℤ_[p]) := by
              rw [prime_mul_dworkDash]
        _ = (dworkDash p x + (m : ℤ_[p])) * (p : ℤ_[p]) := by ring
    exact hterm
  have hgam := moritaGamma_add_natCast_eq_prod x (p ^ (k + 1))
  rw [hodd_pow.neg_one_pow, Nat.cast_pow] at hgam
  rw [hS₀_prod]
  calc (padicPochhammer p (dworkDash p x) (p ^ k) * (p : ℤ_[p]) ^ (p ^ k)) *
        (∏ i ∈ S₁, (x + (i : ℤ_[p]))) * PadicInt.moritaGamma x
      = (padicPochhammer p (dworkDash p x) (p ^ k) * (p : ℤ_[p]) ^ (p ^ k)) *
          ((∏ i ∈ S₁, (x + (i : ℤ_[p]))) * PadicInt.moritaGamma x) := by ring
    _ = (padicPochhammer p (dworkDash p x) (p ^ k) * (p : ℤ_[p]) ^ (p ^ k)) *
          (-PadicInt.moritaGamma (x + (p : ℤ_[p]) ^ (k + 1))) := by
          congr 1
          dsimp only [S₁]
          linear_combination hgam
    _ = -(padicPochhammer p (dworkDash p x) (p ^ k)) * (p : ℤ_[p]) ^ (p ^ k) *
          PadicInt.moritaGamma (x + (p : ℤ_[p]) ^ (k + 1)) := by ring

/-- **Repaired Lemma 2.4**: for any odd prime $p$, $x \in \mathbb{Z}_p$,
and $r \ge 1$,
$$(x)_{p^r} = (-1)^r x^{*_r} \prod_{j=0}^{r-1} \left(p^{p^{r-1-j}}
\frac{\Gamma_p(x^{*_j} + p^{r-j})}{\Gamma_p(x^{*_j})}\right).$$ -/
theorem pochhammer_prime_pow_eq_moritaGamma_prod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : ℤ_[p]) {r : ℕ} (hr : 1 ≤ r) :
    padicPochhammer p x (p ^ r) =
      (-1 : ℤ_[p]) ^ r * dworkDashIter p r x *
        ∏ j ∈ Finset.range r,
          ((p : ℤ_[p]) ^ (p ^ (r - 1 - j)) *
            moritaGammaRatio p
              (dworkDashIter p j x + (p : ℤ_[p]) ^ (r - j))
              (dworkDashIter p j x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction m generalizing x with
  | zero =>
    simp only [Nat.add_zero, pow_one, dworkDashIter_one, Finset.range_one, Finset.prod_singleton,
      Nat.sub_self, pow_zero, dworkDashIter_zero, tsub_zero]
    have hstep := pochhammer_prime_pow_succ_step hp2 x 0
    rw [zero_add, pow_one, pow_zero] at hstep
    have h1 : padicPochhammer p (dworkDash p x) 1 = dworkDash p x := by
      rw [padicPochhammer_succ, padicPochhammer_zero, Nat.cast_zero, add_zero, one_mul]
    rw [h1] at hstep
    simpa [mul_assoc] using hstep
  | succ m ih =>
    have hstep := pochhammer_prime_pow_succ_step hp2 x (1 + m)
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, hstep, ih (dworkDash p x)]
    rw [Finset.prod_range_succ']
    have hiter_succ : dworkDashIter p (1 + m) (dworkDash p x) =
        dworkDashIter p ((1 + m) + 1) x := by
      rw [dworkDashIter_def, dworkDashIter_def, ← Function.iterate_succ_apply]
    have hterm_eq : ∀ j ∈ Finset.range (1 + m),
        (p : ℤ_[p]) ^ (p ^ (1 + m - 1 - j)) *
          moritaGammaRatio p
            (dworkDashIter p j (dworkDash p x) + (p : ℤ_[p]) ^ (1 + m - j))
            (dworkDashIter p j (dworkDash p x)) =
        (p : ℤ_[p]) ^ (p ^ ((1 + m) + 1 - 1 - (j + 1))) *
          moritaGammaRatio p
            (dworkDashIter p (j + 1) x + (p : ℤ_[p]) ^ ((1 + m) + 1 - (j + 1)))
            (dworkDashIter p (j + 1) x) := by
      intro j _
      have he1 : 1 + m - 1 - j = (1 + m) + 1 - 1 - (j + 1) := by omega
      have he2 : 1 + m - j = (1 + m) + 1 - (j + 1) := by omega
      have hj_iter : dworkDashIter p j (dworkDash p x) = dworkDashIter p (j + 1) x := by
        rw [dworkDashIter_def, dworkDashIter_def, ← Function.iterate_succ_apply]
      rw [he1, he2, hj_iter]
    rw [Finset.prod_congr rfl hterm_eq, hiter_succ]
    simp only [Nat.add_sub_cancel, dworkDashIter_zero, tsub_zero, pow_succ']
    ring

/-- **Counterexample to Unrepaired Lemma 2.4**: for $p = 3$,
$x = 2 \in \mathbb{Z}_3$, and $r = 2$, $(2)_9 = 3628800 \ne 14515200$, showing that the
unshifted-argument product $\prod_{j=1}^r p^{p^{j-1}} \frac{\Gamma_p(x + p^j)}{\Gamma_p(x)}$ in
Lemma 2.4 of `arXiv:2602.13001` does not equal $(x)_{p^r}$ when $r \ge 2$. -/
theorem not_unrepaired_pochreduce :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    padicPochhammer 3 (2 : ℤ_[3]) (3 ^ 2) ≠
      (-1 : ℤ_[3]) ^ 2 * dworkDashIter 3 2 (2 : ℤ_[3]) *
        ∏ j ∈ Finset.Icc 1 2,
          ((3 : ℤ_[3]) ^ (3 ^ (j - 1)) *
            moritaGammaRatio 3 ((2 : ℤ_[3]) + (3 : ℤ_[3]) ^ j) (2 : ℤ_[3])) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu3 : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit ((n : ℕ) : ℤ_[3]) := fun n hn ↦ by
    rw [← PadicInt.ofRat_natCast 3 n]
    exact PadicInt.isUnit_ofRat (by simp) (by simpa using hn)
  have hgam0 : PadicInt.moritaGamma (p := 3) 0 = 1 := PadicInt.moritaGamma_zero
  have hgam1 : PadicInt.moritaGamma (p := 3) 1 = -1 := by
    rw [show (1 : ℤ_[3]) = 0 + 1 by ring, PadicInt.moritaGamma_add_one_of_dvd (dvd_zero _)]
    rw [hgam0]
    ring
  have hgam2 : PadicInt.moritaGamma (p := 3) 2 = 1 := by
    rw [show (2 : ℤ_[3]) = 1 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit isUnit_one, hgam1]
    ring
  have hgam3 : PadicInt.moritaGamma (p := 3) 3 = -2 := by
    rw [show (3 : ℤ_[3]) = 2 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit (by simpa using hu3 2 (by decide)), hgam2]
    ring
  have hgam4 : PadicInt.moritaGamma (p := 3) 4 = 2 := by
    have hdvd3 : ((3 : ℕ) : ℤ_[3]) ∣ (3 : ℤ_[3]) := dvd_rfl
    rw [show (4 : ℤ_[3]) = 3 + 1 by ring, PadicInt.moritaGamma_add_one_of_dvd hdvd3, hgam3]
    ring
  have hgam5 : PadicInt.moritaGamma (p := 3) 5 = -8 := by
    rw [show (5 : ℤ_[3]) = 4 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit (by simpa using hu3 4 (by decide)), hgam4]
    ring
  have hgam6 : PadicInt.moritaGamma (p := 3) 6 = 40 := by
    rw [show (6 : ℤ_[3]) = 5 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit (by simpa using hu3 5 (by decide)), hgam5]
    ring
  have hgam7 : PadicInt.moritaGamma (p := 3) 7 = -40 := by
    have hdvd6 : ((3 : ℕ) : ℤ_[3]) ∣ (6 : ℤ_[3]) := ⟨2, by norm_num⟩
    rw [show (7 : ℤ_[3]) = 6 + 1 by ring, PadicInt.moritaGamma_add_one_of_dvd hdvd6, hgam6]
  have hgam8 : PadicInt.moritaGamma (p := 3) 8 = 280 := by
    rw [show (8 : ℤ_[3]) = 7 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit (by simpa using hu3 7 (by decide)), hgam7]
    ring
  have hgam9 : PadicInt.moritaGamma (p := 3) 9 = -2240 := by
    rw [show (9 : ℤ_[3]) = 8 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit (by simpa using hu3 8 (by decide)), hgam8]
    ring
  have hgam10 : PadicInt.moritaGamma (p := 3) 10 = 2240 := by
    have hdvd9 : ((3 : ℕ) : ℤ_[3]) ∣ (9 : ℤ_[3]) := ⟨3, by norm_num⟩
    rw [show (10 : ℤ_[3]) = 9 + 1 by ring, PadicInt.moritaGamma_add_one_of_dvd hdvd9, hgam9]
    ring
  have hgam11 : PadicInt.moritaGamma (p := 3) 11 = -22400 := by
    rw [show (11 : ℤ_[3]) = 10 + 1 by ring,
      PadicInt.moritaGamma_add_one_of_isUnit (by simpa using hu3 10 (by decide)), hgam10]
    ring
  have hratio5 : moritaGammaRatio 3 ((2 : ℤ_[3]) + (3 : ℤ_[3]) ^ 1) (2 : ℤ_[3]) = -8 := by
    apply mul_moritaGamma_cancel (2 : ℤ_[3])
    rw [moritaGammaRatio_mul_right, show (2 : ℤ_[3]) + (3 : ℤ_[3]) ^ 1 = 5 by norm_num,
      hgam5, hgam2]
    ring
  have hratio11 : moritaGammaRatio 3 ((2 : ℤ_[3]) + (3 : ℤ_[3]) ^ 2) (2 : ℤ_[3]) = -22400 := by
    apply mul_moritaGamma_cancel (2 : ℤ_[3])
    rw [moritaGammaRatio_mul_right, show (2 : ℤ_[3]) + (3 : ℤ_[3]) ^ 2 = 11 by norm_num,
      hgam11, hgam2]
    ring
  have hdash2 : dworkDashIter 3 2 (2 : ℤ_[3]) = 1 := by
    have hd1 : dworkDash 3 (2 : ℤ_[3]) = 1 := by
      apply dworkDash_eq_of_prime_mul_eq (y := 1)
      have happr : (-(2 : ℤ_[3])).appr 1 = 1 := by
        have hspec : (3 : ℤ_[3]) ^ 1 ∣ (-(2 : ℤ_[3])) - ((-(2 : ℤ_[3])).appr 1 : ℤ_[3]) :=
          Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (-(2 : ℤ_[3])))
        have hlt := (-(2 : ℤ_[3])).appr_lt 1
        have hsub : (3 : ℤ_[3]) ^ 1 ∣ ((((-(2 : ℤ_[3])).appr 1 : ℤ) - 1 : ℤ) : ℤ_[3]) := by
          have heq : ((((-(2 : ℤ_[3])).appr 1 : ℤ) - 1 : ℤ) : ℤ_[3]) =
              ((-(2 : ℤ_[3])) - 1) - ((-(2 : ℤ_[3])) - ((-(2 : ℤ_[3])).appr 1 : ℤ_[3])) := by
            push_cast; ring
          rw [heq]
          exact dvd_sub ⟨-1, by norm_num⟩ hspec
        have hzdvd : ((3 ^ 1 : ℕ) : ℤ) ∣ (((-(2 : ℤ_[3])).appr 1 : ℤ) - 1) :=
          (PadicInt.pow_p_dvd_int_iff 1 _).mp hsub
        omega
      rw [happr]
      norm_num
    rw [dworkDashIter_succ, dworkDashIter_one, hd1, dworkDash_one]
  have hprod : ∏ j ∈ Finset.Icc 1 2,
      ((3 : ℤ_[3]) ^ (3 ^ (j - 1)) *
        moritaGammaRatio 3 ((2 : ℤ_[3]) + (3 : ℤ_[3]) ^ j) (2 : ℤ_[3])) = 14515200 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_pair (by decide), hratio5, hratio11]
    norm_num
  have hlhs : padicPochhammer 3 (2 : ℤ_[3]) (3 ^ 2) = 3628800 := by
    rw [show (3 : ℕ) ^ 2 = 9 by decide, padicPochhammer_eq_prod_range, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  dsimp only
  rw [hlhs, hdash2, hprod]
  intro hEq
  have hzero : ((10886400 : ℕ) : ℤ_[3]) = 0 := by
    have : (14515200 : ℤ_[3]) - (3628800 : ℤ_[3]) = ((10886400 : ℕ) : ℤ_[3]) := by norm_num
    linear_combination -hEq - this
  exact absurd (Nat.cast_injective (R := ℤ_[3]) (hzero.trans (Nat.cast_zero).symm)) (by decide)

/-! ### Lemma 2.5 -/

private lemma padicValRat_half_add_alpha_add_lt {c d s p r j : ℕ} [hp : Fact p.Prime]
    (hd : 2 ≤ d) (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp2 : p ≠ 2) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hj_lt : j < (-PadicInt.ofRat p ((c : ℚ) / (d : ℚ))).appr r)
    (hj_ne : 2 * j + p ^ r + 1 ≠ 2 * (-PadicInt.ofRat p ((c : ℚ) / (d : ℚ))).appr r) :
    padicValRat p (1 / 2 + (c : ℚ) / (d : ℚ) + (j : ℚ)) ≤ (r : ℤ) - 1 := by
  set α : ℚ := (c : ℚ) / (d : ℚ)
  set a : ℕ := (-PadicInt.ofRat p α).appr r
  have ha_lt : a < p ^ r := by simpa [a] using (-PadicInt.ofRat p α).appr_lt r
  have hα_a := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
  rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r] at hα_a
  set uR : ℕ := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
  have hp0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_add : α + (a : ℚ) = ((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ r := by
    have hmul := congrArg (· * (p : ℚ) ^ r) hα_a
    dsimp only [α, a, uR] at hmul ⊢
    rw [div_mul_cancel₀ _ hp0] at hmul
    exact hmul.symm
  set N : ℤ := 2 * (uR : ℤ) * ((p ^ r : ℕ) : ℤ) + (d : ℤ) * (2 * ((j : ℤ) - (a : ℤ)) + 1)
  have hterm_eq : 1 / 2 + α + (j : ℚ) = (N : ℚ) / ((2 * d : ℕ) : ℚ) := by
    have h1 : 1 / 2 + α + (j : ℚ) = (α + (a : ℚ)) + (1 / 2 + (j : ℚ) - (a : ℚ)) := by ring
    rw [h1, hα_add]
    dsimp only [N]
    push_cast
    field_simp [hd0]
    ring
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hq0 : 1 / 2 + α + (j : ℚ) = 0 := by rw [hterm_eq, hN0, Int.cast_zero, zero_div]
    have hα_nonneg : 0 ≤ α := by positivity
    have hj_nonneg : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    linarith
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hp_not_dvd_2d : ¬ p ∣ 2 * d := by
    intro hdvd
    rcases hp.out.dvd_mul.mp hdvd with h2 | hd_dvd
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)
    · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
  have h2d_val0 : multiplicity p (2 * d) = 0 :=
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hp_not_dvd_2d))
  rw [hterm_eq, padicValRat.div (Int.cast_ne_zero.mpr hN_ne)
    (Nat.cast_ne_zero.mpr (by omega)), padicValRat.of_int, padicValRat.of_nat, h2d_val0,
    Nat.cast_zero, sub_zero]
  have hnot_dvd_N : ¬ ((p : ℤ) ^ r ∣ N) := by
    intro hdvd
    have hdvd_second : (p : ℤ) ^ r ∣ (d : ℤ) * (2 * ((j : ℤ) - (a : ℤ)) + 1) := by
      have hdvd_first : (p : ℤ) ^ r ∣ 2 * (uR : ℤ) * ((p ^ r : ℕ) : ℤ) := by
        refine ⟨2 * (uR : ℤ), ?_⟩
        push_cast; ring
      have heq : (d : ℤ) * (2 * ((j : ℤ) - (a : ℤ)) + 1) =
          N - 2 * (uR : ℤ) * ((p ^ r : ℕ) : ℤ) := by dsimp only [N]; ring
      rw [heq]
      exact dvd_sub hdvd hdvd_first
    have hcop_pr_d : Nat.Coprime (p ^ r) d := hpd.pow_left r
    have hdvd_z : (p ^ r : ℕ) ∣ (2 * ((j : ℤ) - (a : ℤ)) + 1).natAbs := by
      have h1 := Int.natCast_dvd.mp hdvd_second
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact hcop_pr_d.dvd_of_dvd_mul_left h1
    obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr hdvd_z
    push_cast at hq
    have hpr_pos : (1 : ℤ) ≤ (p : ℤ) ^ r := one_le_pow₀ (by exact_mod_cast hp.out.pos)
    have hq_bounds : -2 < q ∧ q < 0 := by
      constructor
      · by_contra hle
        have h1 : (p : ℤ) ^ r * (q + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        have h2 : (p : ℤ) ^ r * (q + 2) = (p : ℤ) ^ r * q + 2 * (p : ℤ) ^ r := by ring
        have hpr_nat : ((p ^ r : ℕ) : ℤ) = (p : ℤ) ^ r := by push_cast; rfl
        omega
      · by_contra hge
        have h1 : 0 ≤ (p : ℤ) ^ r * q := mul_nonneg (by omega) (by omega)
        omega
    have hq_eq : q = -1 := by omega
    rw [hq_eq, mul_neg_one] at hq
    have hpr_nat : ((p ^ r : ℕ) : ℤ) = (p : ℤ) ^ r := by push_cast; rfl
    omega
  by_contra hge
  have hr_le : r ≤ padicValInt p N := by omega
  exact hnot_dvd_N ((padicValInt_dvd_iff r N).mpr (Or.inr hr_le))

/-- **Lemma 2.5**: under the conditions of Theorem 1.1, with
$\alpha = c/d$ and $a = \langle -\alpha \rangle_{p^r} =
(-\mathrm{ofRat}\, p\, \alpha).\mathrm{appr}\, r$,
for every $l \in \{0, 1, \dots, a - 1\}$,
$$\frac{(\frac{1}{2} + \alpha)_l}{(\frac{1}{2} + \alpha + p^r)_l} \equiv
\begin{cases}
1 \pmod p, & \text{if } a < (p^r + 1)/2 \text{ or }
  (a \ge (p^r + 1)/2 \text{ and } l < a - (p^r - 1)/2), \\
\dfrac{2\alpha^{*_r} - 1}{2\alpha^{*_r} + 1} \pmod p, &
  \text{if } a \ge (p^r + 1)/2 \text{ and } l \ge a - (p^r - 1)/2.
\end{cases}$$ -/
theorem half_add_pochhammer_div_modEq {c d s p r l : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp2 : p ≠ 2) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r)
    (hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + (c : ℚ) / (d : ℚ)) *
        (1 / 2 + dworkDashRatIter p r ((c : ℚ) / (d : ℚ)))) 0)
    (hl : l < (-PadicInt.ofRat p ((c : ℚ) / (d : ℚ))).appr r) :
    let α := (c : ℚ) / (d : ℚ)
    let a := (-PadicInt.ofRat p α).appr r
    Rat.QModEq p
      (NumberTheory.ratPochhammer (1 / 2 + α) l /
        NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l)
      (if a < (p ^ r + 1) / 2 ∨ l < a - (p ^ r - 1) / 2 then 1
       else (2 * dworkDashRatIter p r α - 1) / (2 * dworkDashRatIter p r α + 1)) := by
  intro α a
  change l < a at hl
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hprOdd : p ^ r % 2 = 1 := by
    have : Odd (p ^ r) := (Nat.odd_iff.mpr hpOdd).pow
    exact Nat.odd_iff.mp this
  have hterm_congr : ∀ j < a, 2 * j + p ^ r + 1 ≠ 2 * a →
      Rat.QModEq p ((1 / 2 + α + (j : ℚ)) / (1 / 2 + α + (j : ℚ) + (p : ℚ) ^ r)) 1 := by
    intro j hj_lt hj_ne
    have hval_le := padicValRat_half_add_alpha_add_lt (p := p) hd hc1 hcd hs1 hsd hcs hp2 hps hr
      hj_lt hj_ne
    set y : ℚ := 1 / 2 + α + (j : ℚ)
    have hy_pos : 0 < y := by dsimp only [y, α]; positivity
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have hypr_pos : 0 < y + (p : ℚ) ^ r := by positivity
    have hypr_ne : y + (p : ℚ) ^ r ≠ 0 := hypr_pos.ne'
    have hdiff : y / (y + (p : ℚ) ^ r) - 1 = -((p : ℚ) ^ r / (y + (p : ℚ) ^ r)) := by
      field_simp [hypr_ne]; ring
    have hmod1 : Rat.QModEq (p ^ 1) (y / (y + (p : ℚ) ^ r)) 1 := by
      rw [Rat.qModEq_prime_pow_iff_padicValRat (m := 1) le_rfl]
      right
      rw [hdiff, padicValRat.neg,
        padicValRat.div (pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hypr_ne]
      have hval_pr : padicValRat p ((p : ℚ) ^ r) = (r : ℤ) := by
        rw [padicValRat.pow (p : ℚ), padicValRat.self hp.out.one_lt]
        simp
      have hval_hypr : padicValRat p (y + (p : ℚ) ^ r) = padicValRat p y := by
        have hlt_val : padicValRat p y < padicValRat p ((p : ℚ) ^ r) := by omega
        exact padicValRat.add_eq_of_lt hypr_ne hy_ne
          (pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hlt_val
      omega
    simpa only [pow_one] using hmod1
  have hprod_eq : NumberTheory.ratPochhammer (1 / 2 + α) l /
      NumberTheory.ratPochhammer (1 / 2 + α + (p : ℚ) ^ r) l =
      ∏ j ∈ Finset.range l,
        ((1 / 2 + α + (j : ℚ)) / (1 / 2 + α + (j : ℚ) + (p : ℚ) ^ r)) := by
    rw [NumberTheory.ratPochhammer_eq_prod_range, NumberTheory.ratPochhammer_eq_prod_range,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod_eq]
  split_ifs with hcase
  · refine (Rat.QModEq.prod (g := fun _ ↦ (1 : ℚ)) (Finset.range l)
        (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans ?_
    · have hj_lt : j < l := Finset.mem_range.mp hj
      have hj_ne : 2 * j + p ^ r + 1 ≠ 2 * a := by omega
      exact (hterm_congr j (by omega) hj_ne).isModIntegral_left (Rat.isModIntegral_one p)
    · have hj_lt : j < l := Finset.mem_range.mp hj
      have hj_ne : 2 * j + p ^ r + 1 ≠ 2 * a := by omega
      exact hterm_congr j (by omega) hj_ne
    · simp
  · push Not at hcase
    set j₀ : ℕ := a - (p ^ r + 1) / 2
    have hj₀_eq : 2 * j₀ + p ^ r + 1 = 2 * a := by omega
    have hj₀_mem : j₀ ∈ Finset.range l := Finset.mem_range.mpr (by omega)
    rw [← Finset.mul_prod_erase (Finset.range l) _ hj₀_mem]
    have hα_a := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
    have hp0 : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hα_add : α + (a : ℚ) = dworkDashRatIter p r α * (p : ℚ) ^ r := by
      have hmul := congrArg (· * (p : ℚ) ^ r) hα_a
      dsimp only [α, a] at hmul ⊢
      rw [div_mul_cancel₀ _ hp0] at hmul
      exact hmul.symm
    have hj₀_q : (j₀ : ℚ) = (a : ℚ) - ((p : ℚ) ^ r + 1) / 2 := by
      have hnat : 2 * j₀ + (p ^ r + 1) = 2 * a := by omega
      have hq : 2 * (j₀ : ℚ) + ((p : ℚ) ^ r + 1) = 2 * (a : ℚ) := by exact_mod_cast hnat
      linarith
    have hj₀_term : (1 / 2 + α + (j₀ : ℚ)) / (1 / 2 + α + (j₀ : ℚ) + (p : ℚ) ^ r) =
        (2 * dworkDashRatIter p r α - 1) / (2 * dworkDashRatIter p r α + 1) := by
      have hnum : 1 / 2 + α + (j₀ : ℚ) =
          (p : ℚ) ^ r * (2 * dworkDashRatIter p r α - 1) / 2 := by
        rw [hj₀_q]
        linear_combination hα_add
      have hden : 1 / 2 + α + (j₀ : ℚ) + (p : ℚ) ^ r =
          (p : ℚ) ^ r * (2 * dworkDashRatIter p r α + 1) / 2 := by
        rw [hj₀_q]
        linear_combination hα_add
      calc (1 / 2 + α + (j₀ : ℚ)) / (1 / 2 + α + (j₀ : ℚ) + (p : ℚ) ^ r)
          = ((p : ℚ) ^ r * (2 * dworkDashRatIter p r α - 1) / 2) /
              ((p : ℚ) ^ r * (2 * dworkDashRatIter p r α + 1) / 2) := by rw [hden, hnum]
        _ = (2 * dworkDashRatIter p r α - 1) / (2 * dworkDashRatIter p r α + 1) := by
              field_simp [hp0]
    have herase_congr : Rat.QModEq p
        (∏ j ∈ (Finset.range l).erase j₀,
          ((1 / 2 + α + (j : ℚ)) / (1 / 2 + α + (j : ℚ) + (p : ℚ) ^ r))) 1 := by
      refine (Rat.QModEq.prod (g := fun _ ↦ (1 : ℚ)) ((Finset.range l).erase j₀)
          (fun j hj ↦ ?_) (fun j hj ↦ ?_)).trans ?_
      · have hj_ne0 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj_lt : j < l := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        have hj_ne : 2 * j + p ^ r + 1 ≠ 2 * a := by omega
        exact (hterm_congr j (by omega) hj_ne).isModIntegral_left (Rat.isModIntegral_one p)
      · have hj_ne0 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hj_lt : j < l := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        have hj_ne : 2 * j + p ^ r + 1 ≠ 2 * a := by omega
        exact hterm_congr j (by omega) hj_ne
      · simp
    have hratio_int : Rat.IsModIntegral p
        ((2 * dworkDashRatIter p r α - 1) / (2 * dworkDashRatIter p r α + 1)) := by
      have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
      have hpd : Nat.Coprime p d := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hs_cop
      have hp_not_dvd_2d : ¬ p ∣ 2 * d := by
        intro hdvd
        rcases hp.out.dvd_mul.mp hdvd with h2 | hd_dvd
        · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.out.ne_one)
        · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
      have hiter_int : ∀ {q : ℚ}, ¬ p ∣ q.den →
          ∀ n : ℕ, Rat.IsModIntegral p (dworkDashRatIter p n q) := by
        intro q hq n
        have hden : ¬ p ∣ (dworkDashRatIter p n q).den := by
          induction n with
          | zero => simpa using hq
          | succ n ih =>
            rw [dworkDashRatIter_succ]
            have hnorm : ‖((dworkDashRat p (dworkDashRatIter p n q) : ℚ) : ℚ_[p])‖ ≤ 1 := by
              have hcoe : ((dworkDash p (PadicInt.ofRat p (dworkDashRatIter p n q)) : ℤ_[p]) :
                  ℚ_[p]) = ((dworkDashRat p (dworkDashRatIter p n q) : ℚ) : ℚ_[p]) := by
                rw [coe_dworkDash, dworkDashRat_def, PadicInt.coe_ofRat ih]
                push_cast
                rfl
              rw [← hcoe, PadicInt.norm_coe]
              exact PadicInt.norm_le_one _
            have hunit := PadicInt.isUnit_den _ hnorm
            rintro ⟨m, hm⟩
            have hnorm1 : ‖(((dworkDashRat p (dworkDashRatIter p n q)).den : ℕ) : ℤ_[p])‖ = 1 :=
              PadicInt.isUnit_iff.mp hunit
            rw [hm, Nat.cast_mul, norm_mul, PadicInt.norm_p] at hnorm1
            have hle_m : ‖(m : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
            have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
            nlinarith [norm_nonneg (m : ℤ_[p]), inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
        exact (hp.out.coprime_iff_not_dvd.mpr hden).symm
      have hhalf_α_den : ¬ p ∣ (1 / 2 + α).den := by
        have hint : Rat.IsModIntegral p (1 / 2 + α) := by
          have heq : 1 / 2 + α = ((d + 2 * c : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
            dsimp only [α]
            push_cast
            field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]
          exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega)
            (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_2d).symm heq).1
        exact hp.out.coprime_iff_not_dvd.mp hint.symm
      have h1_int : Rat.IsModIntegral p (dworkDashRatIter p r (1 / 2 + α)) :=
        hiter_int hhalf_α_den r
      rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r] at hnondeg ⊢
      set uR := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnot_zero_mod : ¬ Rat.QModEq p (1 / 2 + (uR : ℚ) / (d : ℚ)) 0 := by
        intro hzero
        have hmul0 := hzero.mul_left h1_int
        rw [mul_zero] at hmul0
        exact hnondeg hmul0
      have hsum_eq : 1 / 2 + (uR : ℚ) / (d : ℚ) =
          ((d + 2 * uR : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
        push_cast; field_simp [hd0]
      have hp_not_dvd_sum : ¬ p ∣ d + 2 * uR := by
        intro hdvd
        apply hnot_zero_mod
        have hsub_eq : 1 / 2 + (uR : ℚ) / (d : ℚ) - 0 =
            ((d + 2 * uR : ℕ) : ℚ) / ((2 * d : ℕ) : ℚ) := by
          rw [sub_zero]; exact hsum_eq
        have hpair := Rat.isModIntegral_and_dvd_num_of_eq_div (by omega)
          (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_2d).symm hsub_eq
        exact ⟨hpair.1, hpair.2 (Int.natCast_dvd_natCast.mpr hdvd)⟩
      have hcop_sum : Nat.Coprime (d + 2 * uR) p :=
        (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_sum).symm
      have hratio_eq : (2 * ((uR : ℚ) / (d : ℚ)) - 1) / (2 * ((uR : ℚ) / (d : ℚ)) + 1) =
          ((2 * (uR : ℤ) - (d : ℤ) : ℤ) : ℚ) / ((d + 2 * uR : ℕ) : ℚ) := by
        push_cast; field_simp [hd0]; ring
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by omega) hcop_sum hratio_eq).1
    have hmul := (Rat.QModEq.refl p ((2 * dworkDashRatIter p r α - 1) /
      (2 * dworkDashRatIter p r α + 1))).mul hratio_int (Rat.isModIntegral_one p) herase_congr
    rw [mul_one] at hmul
    rw [hj₀_term]
    exact hmul

/-! ### Equation (3.1), Lemma 3.1, and Lemma 3.2 -/

/-- **Equation (3.1)**: for any prime $p \ge 5$,
$$H_{p-1}^{(2)} \equiv H_{(p-1)/2}^{(2)} \equiv 0 \pmod p.$$ -/
theorem quadraticHarmonic_prime_modEq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    Rat.QModEq p (NumberTheory.quadraticHarmonic (p - 1)) 0 ∧
      Rat.QModEq p (NumberTheory.quadraticHarmonic ((p - 1) / 2)) 0 :=
  ⟨NumberTheory.quadraticHarmonic_pred_prime_modEq_zero hp5,
   NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero hp5⟩

private lemma quadraticHarmonic_eq_sum_Icc (n : ℕ) :
    NumberTheory.quadraticHarmonic n = ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2 := by
  induction n with
  | zero => simp [NumberTheory.quadraticHarmonic_def]
  | succ n ih =>
    rw [NumberTheory.quadraticHarmonic_def, Finset.sum_range_succ,
      ← NumberTheory.quadraticHarmonic_def, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

private lemma sum_Icc_split_dvd_prime {p : ℕ} (hp : 0 < p) (M : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 M, f k =
      (∑ k ∈ (Finset.Icc 1 M).filter (fun k ↦ ¬ p ∣ k), f k) +
        ∑ j ∈ Finset.Icc 1 (M / p), f (p * j) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun k ↦ p ∣ k) f).symm
  rw [hsplit, add_comm]
  congr 1
  have hset : (Finset.Icc 1 M).filter (fun k ↦ p ∣ k) = (Finset.Icc 1 (M / p)).image (p * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkM⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0
        simp only [not_le, Nat.lt_one_iff] at hj0
        subst hj0
        simp at hk1
      · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hkM)
    · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
      · exact Nat.mul_pos hp hj1
      · calc p * j ≤ p * (M / p) := Nat.mul_le_mul_left p hjM
          _ ≤ M := Nat.mul_div_le M p
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.eq_of_mul_eq_mul_left hp hab

/-- **Lemma 3.1**: for any prime $p \ge 5$ and positive integer $r$,
$$p^{2r} H_{p^r - 1}^{(2)} \equiv p^{2r} H_{(p^r - 1)/2}^{(2)} \equiv 0 \pmod{p^3}.$$ -/
theorem prime_pow_sq_mul_quadraticHarmonic_modEq_zero {p r : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    Rat.QModEq (p ^ 3) ((p : ℚ) ^ (2 * r) * NumberTheory.quadraticHarmonic (p ^ r - 1)) 0 ∧
      Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ (2 * r) * NumberTheory.quadraticHarmonic ((p ^ r - 1) / 2)) 0 := by
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have h1 : ∀ n : ℕ, 1 ≤ n →
      Rat.QModEq (p ^ 3) ((p : ℚ) ^ (2 * n) * NumberTheory.quadraticHarmonic (p ^ n - 1)) 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h0 : Rat.QModEq (p ^ 1) (NumberTheory.quadraticHarmonic (p - 1)) 0 := by
        rw [pow_one]; exact NumberTheory.quadraticHarmonic_pred_prime_modEq_zero hp5
      exact (h0.mul_prime_pow_modulus (k := 2) (m := 1) le_rfl).congr (by simp) (by simp)
    | succ n hn ih =>
      rw [quadraticHarmonic_eq_sum_Icc (p ^ (n + 1) - 1),
        sum_Icc_split_dvd_prime hp.out.pos (p ^ (n + 1) - 1)]
      have hdiv_eq : (p ^ (n + 1) - 1) / p = p ^ n - 1 := by
        have hp_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
        have hsub : p ^ (n + 1) - 1 = (p - 1) + p * (p ^ n - 1) := by
          have hmul : p * (p ^ n - 1) + p = p * p ^ n := by
            cases hpn : p ^ n with
            | zero => omega
            | succ m =>
              have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
              rw [this]
              ring
          rw [pow_succ']
          omega
        rw [hsub, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv_eq]
      have hnon_dvd_int : Rat.IsModIntegral p
          (∑ k ∈ (Finset.Icc 1 (p ^ (n + 1) - 1)).filter (fun k ↦ ¬ p ∣ k),
            (1 : ℚ) / (k : ℚ) ^ 2) := by
        refine Rat.isModIntegral_sum _ _ fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        have hcop : (k ^ 2).Coprime p :=
          ((hp.out.coprime_iff_not_dvd.mpr hk.2).symm).pow_left 2
        have heq : (1 : ℚ) / (k : ℚ) ^ 2 = ((1 : ℤ) : ℚ) / ((k ^ 2 : ℕ) : ℚ) := by
          push_cast; ring
        exact (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero 2 (by omega)) hcop heq).1
      have hterm1 : Rat.QModEq (p ^ 3)
          ((p : ℚ) ^ (2 * (n + 1)) *
            ∑ k ∈ (Finset.Icc 1 (p ^ (n + 1) - 1)).filter (fun k ↦ ¬ p ∣ k),
              (1 : ℚ) / (k : ℚ) ^ 2) 0 :=
        Rat.qModEq_mul_prime_pow_zero hnon_dvd_int (by omega)
      have hterm2_eq : (p : ℚ) ^ (2 * (n + 1)) *
          ∑ j ∈ Finset.Icc 1 (p ^ n - 1), (1 : ℚ) / ((p * j : ℕ) : ℚ) ^ 2 =
          (p : ℚ) ^ (2 * n) * NumberTheory.quadraticHarmonic (p ^ n - 1) := by
        rw [quadraticHarmonic_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        push_cast
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
        field_simp [hp0]
      rw [mul_add, hterm2_eq]
      exact (hterm1.add ih).congr rfl (by ring)
  have h2 : ∀ n : ℕ, 1 ≤ n →
      Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ (2 * n) * NumberTheory.quadraticHarmonic ((p ^ n - 1) / 2)) 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h0 : Rat.QModEq (p ^ 1) (NumberTheory.quadraticHarmonic ((p - 1) / 2)) 0 := by
        rw [pow_one]; exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero hp5
      exact (h0.mul_prime_pow_modulus (k := 2) (m := 1) le_rfl).congr (by simp) (by simp)
    | succ n hn ih =>
      rw [quadraticHarmonic_eq_sum_Icc ((p ^ (n + 1) - 1) / 2),
        sum_Icc_split_dvd_prime hp.out.pos ((p ^ (n + 1) - 1) / 2)]
      have hdiv_eq : ((p ^ (n + 1) - 1) / 2) / p = (p ^ n - 1) / 2 := by
        have hp_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
        have hpn_odd : p ^ n % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hpOdd).pow)
        set q := (p ^ n - 1) / 2
        have hq : p ^ n = 2 * q + 1 := by omega
        have hsub : (p ^ (n + 1) - 1) / 2 = (p - 1) / 2 + p * q := by
          rw [pow_succ', hq]
          have hmul : p * (2 * q + 1) = 2 * (p * q) + p := by ring
          omega
        rw [hsub, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv_eq]
      have hnon_dvd_int : Rat.IsModIntegral p
          (∑ k ∈ (Finset.Icc 1 ((p ^ (n + 1) - 1) / 2)).filter (fun k ↦ ¬ p ∣ k),
            (1 : ℚ) / (k : ℚ) ^ 2) := by
        refine Rat.isModIntegral_sum _ _ fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        have hcop : (k ^ 2).Coprime p :=
          ((hp.out.coprime_iff_not_dvd.mpr hk.2).symm).pow_left 2
        have heq : (1 : ℚ) / (k : ℚ) ^ 2 = ((1 : ℤ) : ℚ) / ((k ^ 2 : ℕ) : ℚ) := by
          push_cast; ring
        exact (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero 2 (by omega)) hcop heq).1
      have hterm1 : Rat.QModEq (p ^ 3)
          ((p : ℚ) ^ (2 * (n + 1)) *
            ∑ k ∈ (Finset.Icc 1 ((p ^ (n + 1) - 1) / 2)).filter (fun k ↦ ¬ p ∣ k),
              (1 : ℚ) / (k : ℚ) ^ 2) 0 :=
        Rat.qModEq_mul_prime_pow_zero hnon_dvd_int (by omega)
      have hterm2_eq : (p : ℚ) ^ (2 * (n + 1)) *
          ∑ j ∈ Finset.Icc 1 ((p ^ n - 1) / 2), (1 : ℚ) / ((p * j : ℕ) : ℚ) ^ 2 =
          (p : ℚ) ^ (2 * n) * NumberTheory.quadraticHarmonic ((p ^ n - 1) / 2) := by
        rw [quadraticHarmonic_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        push_cast
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
        field_simp [hp0]
      rw [mul_add, hterm2_eq]
      exact (hterm1.add ih).congr rfl (by ring)
  exact ⟨h1 r hr, h2 r hr⟩

/-- **Lemma 3.2, Equation (3.3)**: under the conditions of
Theorem 1.1, with $\alpha = c/d$ and $a = \langle -\alpha \rangle_{p^r}$,
$$p^{2r} \sum_{l=1}^{a} \frac{1}{(\alpha + a - l)^2} \equiv
p^2 H_{\alpha^{*_r} p - \alpha^{*_{r-1}}}^{(2)} \pmod{p^3}.$$ -/
theorem harmonic_dash_reduce_one {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp5 : 5 ≤ p) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r) :
    let α := (c : ℚ) / (d : ℚ)
    let a := (-PadicInt.ofRat p α).appr r
    Rat.QModEq (p ^ 3)
      ((p : ℚ) ^ (2 * r) * ∑ l ∈ Finset.Icc 1 a, (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2)
      ((p : ℚ) ^ 2 * NumberTheory.quadraticHarmonic (dashShiftDiff c d s p r (r - 1))) := by
  intro α a
  have hc_cop : Nat.Coprime c d := Nat.Coprime.coprime_mul_right hcs
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set L : ℕ := dashShiftDiff c d s p r (r - 1)
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ r →
      Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ (2 * m) *
          ∑ l ∈ Finset.Icc 1 (dashShiftDiff c d s p r (r - m)),
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ m - (l : ℚ)) ^ 2)
        ((p : ℚ) ^ 2 * NumberTheory.quadraticHarmonic L) := by
    intro m hm1 hmr
    revert hmr
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      have hL_lt : L < p := by
        have hq := natCast_dashShiftDiff (p := p) hd hc1 hcd hs1 hsd hcs hps
          (r := r) (j := r - 1) (by omega)
        rw [Nat.sub_sub_self hr, pow_one] at hq
        rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r,
          dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps (r - 1)] at hq
        have : NeZero d := ⟨by omega⟩
        have hu1 := leastNonnegRes_lt (by omega : 0 < d)
          (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
        have hq_lt : (L : ℚ) < (p : ℚ) := by
          have : (0 : ℚ) ≤ (leastNonnegRes d
              (((((s : ZMod d)⁻¹) ^ (r - 1)).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) := by positivity
          have : (leastNonnegRes d
              (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) < 1 := by
            rw [div_lt_one (by positivity)]; exact_mod_cast hu1
          nlinarith [show (0 : ℚ) < (p : ℚ) by positivity]
        exact_mod_cast hq_lt
      have hsum_congr : Rat.QModEq (p ^ 1)
          (∑ l ∈ Finset.Icc 1 L, (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ 1 - (l : ℚ)) ^ 2)
          (NumberTheory.quadraticHarmonic L) := by
        rw [pow_one, quadraticHarmonic_eq_sum_Icc]
        refine Rat.QModEq.sum (Finset.Icc 1 L) fun l hl ↦ ?_
        simp only [Finset.mem_Icc] at hl
        have hlp : ¬ p ∣ l := Nat.not_dvd_of_pos_of_lt hl.1 (by omega)
        have hcop_l : l.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hlp).symm
        rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
        set uR := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
        have hnot_dvd_num : ¬ p ∣ (uR * p - d * l) := by
          intro hdvd
          have hdvd_dl : p ∣ d * l := by
            have : d * l = uR * p - (uR * p - d * l) := by
              have hle : d * l ≤ uR * p := by
                have hq := natCast_dashShiftDiff (p := p) hd hc1 hcd hs1 hsd hcs hps
                  (r := r) (j := r - 1) (by omega)
                rw [Nat.sub_sub_self hr, pow_one,
                  dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r,
                  dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps (r - 1)] at hq
                have hnonneg : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
                have hnonneg2 : (0 : ℚ) ≤ (leastNonnegRes d
                    (((((s : ZMod d)⁻¹) ^ (r - 1)).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) := by
                  positivity
                have hle_q : (l : ℚ) ≤ (uR : ℚ) / (d : ℚ) * (p : ℚ) := by
                  have : (l : ℚ) ≤ (L : ℚ) := by exact_mod_cast hl.2
                  dsimp only [uR]
                  linarith
                have hmul_q : (d : ℚ) * (l : ℚ) ≤ (uR : ℚ) * (p : ℚ) := by
                  have : (d : ℚ) * ((uR : ℚ) / (d : ℚ) * (p : ℚ)) = (uR : ℚ) * (p : ℚ) := by
                    field_simp [hd0]
                  nlinarith [show (0 : ℚ) < (d : ℚ) by positivity]
                exact_mod_cast hmul_q
              omega
            rw [this]
            exact Nat.dvd_sub (dvd_mul_left p uR) hdvd
          rcases hp.out.dvd_mul.mp hdvd_dl with hd_dvd | hl_dvd
          · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
          · exact hlp hl_dvd
        have hpos_num : 0 < uR * p - d * l := by
          by_contra hle0
          have hle : uR * p ≤ d * l := by omega
          have hq : ((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ 1 - (l : ℚ) ≤ 0 := by
            have hle_q : (uR : ℚ) * (p : ℚ) ≤ (d : ℚ) * (l : ℚ) := by exact_mod_cast hle
            have hle_div : (uR : ℚ) * (p : ℚ) / (d : ℚ) ≤ (d : ℚ) * (l : ℚ) / (d : ℚ) :=
              div_le_div_of_nonneg_right hle_q (by positivity)
            have h1 : ((uR : ℚ) / (d : ℚ)) * (p : ℚ) = (uR : ℚ) * (p : ℚ) / (d : ℚ) := by ring
            have h2 : (d : ℚ) * (l : ℚ) / (d : ℚ) = (l : ℚ) := mul_div_cancel_left₀ _ hd0
            rw [pow_one]
            linarith
          have hq_pos : 0 < (L : ℚ) := Nat.cast_pos.mpr (by omega)
          have hq_l : (l : ℚ) ≤ (L : ℚ) := by exact_mod_cast hl.2
          have hq_def := natCast_dashShiftDiff (p := p) hd hc1 hcd hs1 hsd hcs hps
            (r := r) (j := r - 1) (by omega)
          rw [Nat.sub_sub_self hr, pow_one,
            dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r,
            dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps (r - 1)] at hq_def
          dsimp only [uR] at hq
          have : 0 < (leastNonnegRes d
              (((((s : ZMod d)⁻¹) ^ (r - 1)).val : ℤ) * (c : ℤ)) : ℚ) / (d : ℚ) := by
            have : NeZero d := ⟨by omega⟩
            have hne0 : leastNonnegRes d
                (((((s : ZMod d)⁻¹) ^ (r - 1)).val : ℤ) * (c : ℤ)) ≠ 0 := by
              intro hz
              have hmod := natCast_leastNonnegRes_zmod (n := d)
                (((((s : ZMod d)⁻¹) ^ (r - 1)).val : ℤ) * (c : ℤ))
              rw [hz, Nat.cast_zero] at hmod
              have hunit_s : IsUnit (s : ZMod d) := (ZMod.isUnit_iff_coprime s d).mpr hs_cop
              have hunit_c : IsUnit (c : ZMod d) := (ZMod.isUnit_iff_coprime c d).mpr hc_cop
              have hinv_s : IsUnit ((s : ZMod d)⁻¹) :=
                isUnit_iff_exists_inv.mpr
                  ⟨(s : ZMod d), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hunit_s⟩
              have hunit_prod : IsUnit (((s : ZMod d)⁻¹) ^ (r - 1) * (c : ZMod d)) :=
                (hinv_s.pow _).mul hunit_c
              have hmod' : (((s : ZMod d)⁻¹) ^ (r - 1) * (c : ZMod d)) = 0 := by
                simpa [ZMod.natCast_zmod_val] using hmod.symm
              rw [hmod'] at hunit_prod
              have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
              exact not_isUnit_zero hunit_prod
            positivity
          linarith
        have hcop_den : ((uR * p - d * l) ^ 2 * l ^ 2).Coprime p :=
          (((hp.out.coprime_iff_not_dvd.mpr hnot_dvd_num).symm).pow_left 2).mul_left
            (hcop_l.pow_left 2)
        have hdiff_eq : (1 : ℚ) / (((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ 1 - (l : ℚ)) ^ 2 -
            (1 : ℚ) / (l : ℚ) ^ 2 =
            ((p : ℚ) ^ 1) * (((uR : ℤ) * (2 * (d : ℤ) * (l : ℤ) - (uR : ℤ) * (p : ℤ)) : ℤ) : ℚ) /
              (((uR * p - d * l) ^ 2 * l ^ 2 : ℕ) : ℚ) := by
          have hsub_z : ((uR * p - d * l : ℕ) : ℚ) = (uR : ℚ) * (p : ℚ) - (d : ℚ) * (l : ℚ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsub0 : (uR : ℚ) * (p : ℚ) - (d : ℚ) * (l : ℚ) ≠ 0 := by
            rw [← hsub_z]; exact Nat.cast_ne_zero.mpr (by omega)
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub_z]
          push_cast
          rw [pow_one]
          field_simp [hd0, hl0, hsub0]
          ring
        have hpair := Rat.isModIntegral_and_dvd_num_of_eq_div
          (mul_ne_zero (pow_ne_zero 2 (by omega)) (pow_ne_zero 2 (by omega))) hcop_den
          (show (1 : ℚ) / (((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ 1 - (l : ℚ)) ^ 2 -
            (1 : ℚ) / (l : ℚ) ^ 2 =
            (((p : ℤ) * ((uR : ℤ) * (2 * (d : ℤ) * (l : ℤ) - (uR : ℤ) * (p : ℤ))) : ℤ) : ℚ) /
              (((uR * p - d * l) ^ 2 * l ^ 2 : ℕ) : ℚ) by
            rw [hdiff_eq]; push_cast; ring)
        exact ⟨hpair.1, hpair.2 (dvd_mul_right _ _)⟩
      exact (hsum_congr.mul_prime_pow_modulus (k := 2) (m := 1) le_rfl).congr (by ring) (by ring)
    | succ m hm1 ih =>
      intro hmr
      set N := dashShiftDiff c d s p r (r - (m + 1))
      set M := dashShiftDiff c d s p r (r - m)
      have hdiv_eq : N / p = M := by
        have hstep := sub_dworkDashRatIter_div_prime (p := p) hd hc1 hcd hs1 hsd hcs hps
          (r := r) (j := r - (m + 1)) (by omega)
        have hidx : r - (m + 1) + 1 = r - m := by omega
        rwa [hidx] at hstep
      rw [sum_Icc_split_dvd_prime hp.out.pos N, hdiv_eq]
      have hnon_dvd_int : Rat.IsModIntegral p
          (∑ l ∈ (Finset.Icc 1 N).filter (fun l ↦ ¬ p ∣ l),
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ (m + 1) - (l : ℚ)) ^ 2) := by
        refine Rat.isModIntegral_sum _ _ fun l hl ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hl
        rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
        set uR := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
        set Z : ℤ := (uR : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) - (d : ℤ) * (l : ℤ)
        have hnot_dvd : ¬ p ∣ Z.natAbs := by
          intro hdvd
          have hzdvd : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr hdvd
          have hdvd_first : (p : ℤ) ∣ (uR : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) := by
            have : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
            exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr this) _
          have hdvd_dl : p ∣ d * l := by
            have : (d : ℤ) * (l : ℤ) = (uR : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) - Z := by
              dsimp only [Z]; ring
            have hzd : (p : ℤ) ∣ ((d * l : ℕ) : ℤ) := by
              push_cast; rw [this]; exact dvd_sub hdvd_first hzdvd
            exact Int.natCast_dvd_natCast.mp hzd
          rcases hp.out.dvd_mul.mp hdvd_dl with hd_dvd | hl_dvd
          · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
          · exact hl.2 hl_dvd
        have hne0 : Z ≠ 0 := by
          intro h0
          apply hnot_dvd
          rw [h0, Int.natAbs_zero]
          exact dvd_zero p
        have hcop_den : (Z.natAbs ^ 2).Coprime p :=
          ((hp.out.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_left 2
        have heq : (1 : ℚ) / (((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ (m + 1) - (l : ℚ)) ^ 2 =
            (((d ^ 2 : ℕ) : ℤ) : ℚ) / (((Z.natAbs ^ 2 : ℕ) : ℚ)) := by
          have hzq2 : ((Z.natAbs ^ 2 : ℕ) : ℚ) = (Z : ℚ) ^ 2 := by
            simp
          rw [hzq2]
          dsimp only [Z]
          push_cast
          field_simp [hd0]
        exact (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hne0))
          hcop_den heq).1
      have hterm1 : Rat.QModEq (p ^ 3)
          ((p : ℚ) ^ (2 * (m + 1)) *
            ∑ l ∈ (Finset.Icc 1 N).filter (fun l ↦ ¬ p ∣ l),
              (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ (m + 1) - (l : ℚ)) ^ 2) 0 :=
        Rat.qModEq_mul_prime_pow_zero hnon_dvd_int (by omega)
      have hterm2_eq : (p : ℚ) ^ (2 * (m + 1)) *
          ∑ k ∈ Finset.Icc 1 M,
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ (m + 1) - ((p * k : ℕ) : ℚ)) ^ 2 =
          (p : ℚ) ^ (2 * m) *
            ∑ k ∈ Finset.Icc 1 M,
              (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ m - (k : ℚ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        have hpow_m : (p : ℚ) ^ (m + 1) = (p : ℚ) * (p : ℚ) ^ m := pow_succ' (p : ℚ) m
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, hpow_m]
        have hsub_eq : dworkDashRatIter p r α * ((p : ℚ) * (p : ℚ) ^ m) - (p : ℚ) * (k : ℚ) =
            (p : ℚ) * (dworkDashRatIter p r α * (p : ℚ) ^ m - (k : ℚ)) := by ring
        rw [hsub_eq]
        field_simp [hp0]
      rw [mul_add, hterm2_eq]
      exact (hterm1.add (ih (by omega))).congr rfl (by ring)
  have hfinal := hind r hr le_rfl
  rw [Nat.sub_self] at hfinal
  have hN0 : dashShiftDiff c d s p r 0 = a := by
    have hq0 := natCast_dashShiftDiff (p := p) hd hc1 hcd hs1 hsd hcs hps
      (r := r) (j := 0) (by omega)
    rw [Nat.sub_zero, dworkDashRatIter_zero] at hq0
    have hα_a := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
    have hmul := congrArg (· * (p : ℚ) ^ r) hα_a
    dsimp only [α, a] at hmul hq0 ⊢
    rw [div_mul_cancel₀ _ (pow_ne_zero r hp0)] at hmul
    have hcast : (dashShiftDiff c d s p r 0 : ℚ) =
        ((-PadicInt.ofRat p ((c : ℚ) / (d : ℚ))).appr r : ℚ) := by linarith
    exact_mod_cast hcast
  have hα_a := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
  have hmul := congrArg (· * (p : ℚ) ^ r) hα_a
  dsimp only [α, a] at hmul hfinal ⊢
  rw [div_mul_cancel₀ _ (pow_ne_zero r hp0)] at hmul
  rw [hN0] at hfinal
  convert hfinal using 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hmul]

/-- **Lemma 3.2, Equation (3.4)**: under the conditions of
Theorem 1.1, with $\alpha = c/d$ and $a = \langle -\alpha \rangle_{p^r}$,
$$p^{2r} \sum_{l=1}^{(p^r - 1)/2} \frac{1}{(\alpha + a - l)^2} \equiv 0 \pmod{p^3}.$$ -/
theorem harmonic_dash_reduce_two {c d s p r : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d)
    (hc1 : 1 ≤ c) (hcd : c ≤ d) (hs1 : 1 ≤ s) (hsd : s ≤ d)
    (hcs : Nat.Coprime (c * s) d) (hp5 : 5 ≤ p) (hps : p ≡ s [MOD d]) (hr : 1 ≤ r) :
    let α := (c : ℚ) / (d : ℚ)
    let a := (-PadicInt.ofRat p α).appr r
    Rat.QModEq (p ^ 3)
      ((p : ℚ) ^ (2 * r) *
        ∑ l ∈ Finset.Icc 1 ((p ^ r - 1) / 2), (1 : ℚ) / (α + (a : ℚ) - (l : ℚ)) ^ 2) 0 := by
  intro α a
  have hs_cop : Nat.Coprime s d := Nat.Coprime.coprime_mul_left hcs
  have hpd : Nat.Coprime p d := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hps, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hs_cop
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hind : ∀ m : ℕ, 1 ≤ m →
      Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ (2 * m) *
          ∑ l ∈ Finset.Icc 1 ((p ^ m - 1) / 2),
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ m - (l : ℚ)) ^ 2) 0 := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      have hsum_congr : Rat.QModEq (p ^ 1)
          (∑ l ∈ Finset.Icc 1 ((p - 1) / 2),
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ 1 - (l : ℚ)) ^ 2)
          (NumberTheory.quadraticHarmonic ((p - 1) / 2)) := by
        rw [pow_one, quadraticHarmonic_eq_sum_Icc]
        refine Rat.QModEq.sum (Finset.Icc 1 ((p - 1) / 2)) fun l hl ↦ ?_
        simp only [Finset.mem_Icc] at hl
        have hlp : ¬ p ∣ l := Nat.not_dvd_of_pos_of_lt hl.1 (by omega)
        have hcop_l : l.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hlp).symm
        rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
        set uR := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
        set Z : ℤ := (uR : ℤ) * (p : ℤ) - (d : ℤ) * (l : ℤ)
        have hnot_dvd_num : ¬ p ∣ Z.natAbs := by
          intro hdvd
          have hzdvd : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr hdvd
          have hdvd_dl : p ∣ d * l := by
            have : (d : ℤ) * (l : ℤ) = (uR : ℤ) * (p : ℤ) - Z := by dsimp only [Z]; ring
            have hzd : (p : ℤ) ∣ ((d * l : ℕ) : ℤ) := by
              push_cast; rw [this]; exact dvd_sub (dvd_mul_left _ _) hzdvd
            exact Int.natCast_dvd_natCast.mp hzd
          rcases hp.out.dvd_mul.mp hdvd_dl with hd_dvd | hl_dvd
          · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
          · exact hlp hl_dvd
        have hne0 : Z ≠ 0 := by
          intro h0
          apply hnot_dvd_num
          rw [h0, Int.natAbs_zero]
          exact dvd_zero p
        have hcop_den : (Z.natAbs ^ 2 * l ^ 2).Coprime p :=
          (((hp.out.coprime_iff_not_dvd.mpr hnot_dvd_num).symm).pow_left 2).mul_left
            (hcop_l.pow_left 2)
        have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hZ0 : (Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hne0
        have hpair := Rat.isModIntegral_and_dvd_num_of_eq_div
          (mul_ne_zero (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hne0)) (pow_ne_zero 2 (by omega)))
          hcop_den
          (show (1 : ℚ) / (((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ 1 - (l : ℚ)) ^ 2 -
            (1 : ℚ) / (l : ℚ) ^ 2 =
            (((p : ℤ) * ((uR : ℤ) * (2 * (d : ℤ) * (l : ℤ) - (uR : ℤ) * (p : ℤ))) : ℤ) : ℚ) /
              (((Z.natAbs ^ 2 * l ^ 2 : ℕ) : ℚ)) by
            have hzq2 : ((Z.natAbs ^ 2 : ℕ) : ℚ) = (Z : ℚ) ^ 2 := by
              simp
            rw [Nat.cast_mul, hzq2]
            have hZ_q : (Z : ℚ) = (uR : ℚ) * (p : ℚ) - (d : ℚ) * (l : ℚ) := by
              dsimp only [Z]; push_cast; rfl
            rw [pow_one]
            have hsub0 : (uR : ℚ) * (p : ℚ) - (d : ℚ) * (l : ℚ) ≠ 0 := by
              rw [← hZ_q]; exact hZ0
            rw [hZ_q]
            push_cast
            field_simp [hd0, hl0, hsub0]
            ring)
        exact ⟨hpair.1, hpair.2 (dvd_mul_right _ _)⟩
      have h0 : Rat.QModEq (p ^ 1) (NumberTheory.quadraticHarmonic ((p - 1) / 2)) 0 := by
        rw [pow_one]; exact NumberTheory.quadraticHarmonic_half_pred_prime_modEq_zero hp5
      exact ((hsum_congr.trans h0).mul_prime_pow_modulus (k := 2) (m := 1) le_rfl).congr
        (by simp) (by simp)
    | succ m hm1 ih =>
      rw [sum_Icc_split_dvd_prime hp.out.pos ((p ^ (m + 1) - 1) / 2)]
      have hdiv_eq : ((p ^ (m + 1) - 1) / 2) / p = (p ^ m - 1) / 2 := by
        have hp_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
        have hpn_odd : p ^ m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hpOdd).pow)
        set q := (p ^ m - 1) / 2
        have hq : p ^ m = 2 * q + 1 := by omega
        have hsub : (p ^ (m + 1) - 1) / 2 = (p - 1) / 2 + p * q := by
          rw [pow_succ', hq]
          have hmul : p * (2 * q + 1) = 2 * (p * q) + p := by ring
          omega
        rw [hsub, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv_eq]
      have hnon_dvd_int : Rat.IsModIntegral p
          (∑ l ∈ (Finset.Icc 1 ((p ^ (m + 1) - 1) / 2)).filter (fun l ↦ ¬ p ∣ l),
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ (m + 1) - (l : ℚ)) ^ 2) := by
        refine Rat.isModIntegral_sum _ _ fun l hl ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hl
        rw [dworkDashRatIter_div_eq hd hc1 hcd hs1 hsd hcs hps r]
        set uR := leastNonnegRes d (((((s : ZMod d)⁻¹) ^ r).val : ℤ) * (c : ℤ))
        set Z : ℤ := (uR : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) - (d : ℤ) * (l : ℤ)
        have hnot_dvd : ¬ p ∣ Z.natAbs := by
          intro hdvd
          have hzdvd : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr hdvd
          have hdvd_first : (p : ℤ) ∣ (uR : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) := by
            have : p ∣ p ^ (m + 1) := dvd_pow_self p (by omega)
            exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr this) _
          have hdvd_dl : p ∣ d * l := by
            have : (d : ℤ) * (l : ℤ) = (uR : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) - Z := by
              dsimp only [Z]; ring
            have hzd : (p : ℤ) ∣ ((d * l : ℕ) : ℤ) := by
              push_cast; rw [this]; exact dvd_sub hdvd_first hzdvd
            exact Int.natCast_dvd_natCast.mp hzd
          rcases hp.out.dvd_mul.mp hdvd_dl with hd_dvd | hl_dvd
          · exact hp.out.not_dvd_one (hpd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd_dvd)
          · exact hl.2 hl_dvd
        have hne0 : Z ≠ 0 := by
          intro h0
          apply hnot_dvd
          rw [h0, Int.natAbs_zero]
          exact dvd_zero p
        have hcop_den : (Z.natAbs ^ 2).Coprime p :=
          ((hp.out.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_left 2
        have heq : (1 : ℚ) / (((uR : ℚ) / (d : ℚ)) * (p : ℚ) ^ (m + 1) - (l : ℚ)) ^ 2 =
            (((d ^ 2 : ℕ) : ℤ) : ℚ) / (((Z.natAbs ^ 2 : ℕ) : ℚ)) := by
          have hzq2 : ((Z.natAbs ^ 2 : ℕ) : ℚ) = (Z : ℚ) ^ 2 := by
            simp
          rw [hzq2]
          dsimp only [Z]
          push_cast
          field_simp [hd0]
        exact (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hne0))
          hcop_den heq).1
      have hterm1 : Rat.QModEq (p ^ 3)
          ((p : ℚ) ^ (2 * (m + 1)) *
            ∑ l ∈ (Finset.Icc 1 ((p ^ (m + 1) - 1) / 2)).filter (fun l ↦ ¬ p ∣ l),
              (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ (m + 1) - (l : ℚ)) ^ 2) 0 :=
        Rat.qModEq_mul_prime_pow_zero hnon_dvd_int (by omega)
      have hterm2_eq : (p : ℚ) ^ (2 * (m + 1)) *
          ∑ k ∈ Finset.Icc 1 ((p ^ m - 1) / 2),
            (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ (m + 1) - ((p * k : ℕ) : ℚ)) ^ 2 =
          (p : ℚ) ^ (2 * m) *
            ∑ k ∈ Finset.Icc 1 ((p ^ m - 1) / 2),
              (1 : ℚ) / (dworkDashRatIter p r α * (p : ℚ) ^ m - (k : ℚ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        have hpow_m : (p : ℚ) ^ (m + 1) = (p : ℚ) * (p : ℚ) ^ m := pow_succ' (p : ℚ) m
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, hpow_m]
        have hsub_eq : dworkDashRatIter p r α * ((p : ℚ) * (p : ℚ) ^ m) - (p : ℚ) * (k : ℚ) =
            (p : ℚ) * (dworkDashRatIter p r α * (p : ℚ) ^ m - (k : ℚ)) := by ring
        rw [hsub_eq]
        field_simp [hp0]
      rw [mul_add, hterm2_eq]
      exact (hterm1.add ih).congr rfl (by ring)
  have hfinal := hind r hr
  have hα_a := dworkDashRatIter_eq_add_appr_div_pow (p := p) hd hc1 hcd hs1 hsd hcs hps hr
  have hmul := congrArg (· * (p : ℚ) ^ r) hα_a
  dsimp only [α, a] at hmul hfinal ⊢
  rw [div_mul_cancel₀ _ (pow_ne_zero r hp0)] at hmul
  convert hfinal using 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hmul]

end Papers.arxiv_2602_13001

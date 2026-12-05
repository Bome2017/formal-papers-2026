module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John B. Friedlander, "A weaker but simpler
   sieve inequality", arXiv:2607.05707, https://arxiv.org/abs/2607.05707, DOI:
   https://doi.org/10.1093/qmath/haag038. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05707.Defs
public import PaperLib.NumberTheory.Sieve.Basic
public import PaperLib.NumberTheory.Sieve.DualDensity
public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
import Mathlib.Data.Nat.Choose.Sum

/-!
# Selberg Identities, Quadratic Forms, and $\Lambda^2$ Bounds for `arXiv:2607.05707`

Formalization of Sections 2 and 3 (`atlett.tex`, equations `(2.3)`–`(2.13)` and the Remark
identity for $W$) from John B. Friedlander's *A weaker but simpler sieve inequality*
(`arXiv:2607.05707`), using standard Lean axioms:

- **Euler-product reciprocal sums**: squarefree divisor sums of $1 / f'(\eta)$ and
  $1 / \varphi(\eta)$.
- **General quadratic and linear sieve identities**: `(2.12)` via dual sieve densities,
  `(2.11)` via $\Lambda^2$ diagonalization, Proposition `(2.10)` in general multiplicative
  form, and `(2.13)`.
- **Totient and non-totient quadratic sums**: Selberg's identity `(2.3)` for $U$ and the Remark
  identity for $W$ via `shiftedDivisorTheta`.
- **Upper bounds and $\Lambda^2$ weights**: `(2.4)` and `(2.5)`, the $\tau_3$ and $3^{\omega(d)}$
  bounds `(2.6)`, `(2.7)`–`(2.8)` for $\theta_m(\Lambda^2)$, and `(2.9)` for `selbergOptRho`.
-/

public section

namespace Papers.arxiv_2607_05707

open scoped ArithmeticFunction.Moebius

/-! ### Euler-Product Reciprocal-Sum Helpers on Squarefree Moduli -/

private theorem inv_one_sub_inv_eq_one_add_inv {a b : ℝ} (ha : 1 < a) (hb : b = a - 1) :
    (1 - 1 / a)⁻¹ = 1 + 1 / b := by
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  rw [hb]; field_simp; ring

private theorem one_add_inv_eq_div_of_sub_one {a b : ℝ} (ha : 1 < a) (hb : b = a - 1) :
    1 + 1 / b = a / b := by
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  rw [← inv_one_sub_inv_eq_one_add_inv ha hb, hb]; field_simp

private theorem primeFactors_subset_of_dvd {d P : ℕ} (hP : P ≠ 0) (hd : d ∣ P) :
    d.primeFactors ⊆ P.primeFactors :=
  fun _ hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd, hP⟩

private theorem isMultiplicativeOnDivisors_pos {P d : ℕ} (hP : Squarefree P) {f : ℕ → ℝ}
    (hf : Nat.IsMultiplicativeOnDivisors P f) (hf_pos : ∀ p ∈ P.primeFactors, 0 < f p)
    (hd : d ∣ P) : 0 < f d := by
  rw [hf.eq_prod_primeFactors hP hd]
  exact Finset.prod_pos fun p hp ↦ hf_pos p (primeFactors_subset_of_dvd hP.ne_zero hd hp)

private theorem isMultiplicativeOnDivisors_inv {P : ℕ} {f : ℕ → ℝ}
    (hf : Nat.IsMultiplicativeOnDivisors P f) :
    Nat.IsMultiplicativeOnDivisors P (fun d ↦ 1 / f d) := by
  rw [Nat.isMultiplicativeOnDivisors_iff] at hf ⊢
  exact ⟨by rw [hf.1, div_one], fun a b ha hb hcop ↦ by rw [hf.2 ha hb hcop, one_div_mul_one_div]⟩

private theorem isMultiplicativeOnDivisors_totient_cast (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P (fun d ↦ (d.totient : ℝ)) :=
  ⟨by simp, fun _ _ _ _ hcop ↦ by dsimp only; exact_mod_cast Nat.totient_mul hcop⟩

private theorem isMultiplicativeOnDivisors_natCast (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P (fun d : ℕ ↦ (d : ℝ)) :=
  ⟨by simp, fun _ _ _ _ _ ↦ by dsimp only; push_cast; ring⟩

private theorem sum_divisors_eq_prod_one_add_of_isMultiplicativeOnDivisors {Q : ℕ}
    (hQ : Squarefree Q) {g : ℕ → ℝ} (hg : Nat.IsMultiplicativeOnDivisors Q g) :
    ∑ η ∈ Q.divisors, g η = ∏ p ∈ Q.primeFactors, (1 + g p) := by
  refine @Nat.squarefree_induction (fun Q ↦ ∀ g : ℕ → ℝ, Nat.IsMultiplicativeOnDivisors Q g →
      ∑ η ∈ Q.divisors, g η = ∏ p ∈ Q.primeFactors, (1 + g p)) ?_ ?_ Q hQ g hg
  · intro g hg; simp [hg.1]
  · intro p m hp hpm hm ih g hg
    have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
    have hpm_sq : Squarefree (p * m) := Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hm⟩
    have hpf : (p * m).primeFactors = insert p m.primeFactors := by
      rw [hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union]
    have hp_not : p ∉ m.primeFactors := fun h ↦ hpm (Nat.dvd_of_mem_primeFactors h)
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
      ext η
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, hpm_sq.ne_zero,
        hm.ne_zero, and_true, ne_eq, not_false_eq_true]
      constructor
      · intro hη
        by_cases hpη : p ∣ η
        · exact Or.inr ⟨η / p, (mul_dvd_mul_iff_left hp.ne_zero).mp
            (by rwa [Nat.mul_div_cancel' hpη]), Nat.mul_div_cancel' hpη⟩
        · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpη).symm.dvd_of_dvd_mul_left hη)
      · rintro (hη | ⟨d, hd, rfl⟩)
        · exact hη.trans (dvd_mul_left m p)
        · exact mul_dvd_mul_left p hd
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) :=
      Finset.disjoint_left.mpr fun _ hηm hηim ↦ by
        rcases Finset.mem_image.mp hηim with ⟨d, _, rfl⟩
        exact hpm ((dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors hηm))
    have hmul_sum : ∑ η ∈ m.divisors.image (p * ·), g η = g p * ∑ d ∈ m.divisors, g d := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hp.ne_zero hab), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm := Nat.dvd_of_mem_divisors hd
      exact hg.2 (dvd_mul_right p m) (hdm.trans (dvd_mul_left m p)) (hcop.coprime_dvd_right hdm)
    rw [hdiv_eq, Finset.sum_union hdisj, hmul_sum, hpf, Finset.prod_insert hp_not,
      ih g (hg.mono_dvd (dvd_mul_left m p))]
    ring

/-- Euler-product factorization of `∑ η ∈ Q.divisors, 1 / f' η` on any squarefree modulus `Q`
when `f'` is multiplicative on divisors of `Q`. -/
theorem sum_divisors_inv_eq_prod_of_isMultiplicativeOnDivisors {Q : ℕ} (hQ : Squarefree Q)
    {f' : ℕ → ℝ} (hf' : Nat.IsMultiplicativeOnDivisors Q f') :
    ∑ η ∈ Q.divisors, 1 / f' η = ∏ p ∈ Q.primeFactors, (1 + 1 / f' p) :=
  sum_divisors_eq_prod_one_add_of_isMultiplicativeOnDivisors hQ
    (isMultiplicativeOnDivisors_inv hf')

/-- Euler-product evaluation `∑ η ∈ Q.divisors, 1 / φ(η) = Q / φ(Q)` for squarefree `Q`. -/
theorem sum_divisors_inv_totient_eq_div {Q : ℕ} (hQ : Squarefree Q) :
    ∑ η ∈ Q.divisors, 1 / (η.totient : ℝ) = (Q : ℝ) / (Q.totient : ℝ) := by
  rw [sum_divisors_inv_eq_prod_of_isMultiplicativeOnDivisors hQ
    (isMultiplicativeOnDivisors_totient_cast Q)]
  have hloc : ∀ p ∈ Q.primeFactors, 1 + 1 / (p.totient : ℝ) = (p : ℝ) / (p.totient : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact one_add_inv_eq_div_of_sub_one (by exact_mod_cast hpp.one_lt)
      (by rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one])
  rw [Finset.prod_congr rfl hloc, Finset.prod_div_distrib, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hQ,
    ((isMultiplicativeOnDivisors_totient_cast Q).eq_prod_primeFactors hQ dvd_rfl).symm]

private theorem prod_one_sub_inv_totient_eq_div {Q : ℕ} (hQ : Squarefree Q) :
    (∏ p ∈ Q.primeFactors, (1 - 1 / (p : ℝ))) = (Q.totient : ℝ) / (Q : ℝ) := by
  have hloc : ∀ p ∈ Q.primeFactors, 1 - 1 / (p : ℝ) = (p.totient : ℝ) / (p : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    field_simp
  have hQ_eq : (∏ p ∈ Q.primeFactors, (p : ℝ)) = (Q : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hQ]
  have hphi_eq : (∏ p ∈ Q.primeFactors, (p.totient : ℝ)) = (Q.totient : ℝ) :=
    ((isMultiplicativeOnDivisors_totient_cast Q).eq_prod_primeFactors hQ dvd_rfl).symm
  rw [Finset.prod_congr rfl hloc, Finset.prod_div_distrib, hphi_eq, hQ_eq]

/-! ### Identities `(2.12)`, `(2.11)`, Proposition `(2.10)`, and `(2.13)` -/

/-- Linear sieve dual-density identity: for any squarefree `P`, arbitrary sequence `lam`, and
multiplicative functions `f, f'` on divisors of `P` with `1 < f p` and `f' p = f p - 1` on prime
factors of `P`,
`∑ δ ∣ P, λ_δ / f(δ) = (∏ p ∣ P, (1 - 1 / f(p))) ∑ d ∣ P, θ_d / f'(d)`. -/
theorem sum_divisors_div_eq_prod_mul_sum_divisorTheta_div {P : ℕ} (hP : Squarefree P)
    (lam f f' : ℕ → ℝ) (hf : Nat.IsMultiplicativeOnDivisors P f)
    (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    ∑ δ ∈ P.divisors, lam δ / f δ =
      (∏ p ∈ P.primeFactors, (1 - 1 / f p)) *
        ∑ d ∈ P.divisors, divisorTheta lam d / f' d := by
  let g : ℕ → ℝ := fun d ↦ 1 / f d
  have hg : Nat.IsMultiplicativeOnDivisors P g := isMultiplicativeOnDivisors_inv hf
  have hg1 : ∀ p ∈ P.primeFactors, g p ≠ 1 := fun p hp h ↦ by
    have hfp := (hf_prime p hp).1
    have h1 : 1 = f p := (div_eq_one_iff_eq (by linarith)).mp h
    linarith
  have hlhs : ∑ δ ∈ P.divisors, lam δ / f δ = ∑ δ ∈ P.divisors, lam δ * g δ :=
    Finset.sum_congr rfl fun δ _ ↦ by simp only [g]; rw [div_eq_mul_one_div]
  have hrhs_sum : ∑ d ∈ P.divisors, divisorTheta lam d / f' d =
      ∑ d ∈ P.divisors, (∑ k ∈ d.divisors, lam k) * Nat.sieveDualDensity g d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdP := Nat.dvd_of_mem_divisors hd
    rw [Nat.sieveDualDensity_of_squarefree g (hP.squarefree_of_dvd hdP)
      (fun p hp ↦ hg1 p (primeFactors_subset_of_dvd hP.ne_zero hdP hp)),
      divisorTheta_def, div_eq_mul_one_div]
    congr 1
    rw [hf'.eq_prod_primeFactors hP hdP, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hfp, hf'p⟩ := hf_prime p (primeFactors_subset_of_dvd hP.ne_zero hdP hp)
    have hfp0 : f p ≠ 0 := by linarith
    have hf'p0 : f' p ≠ 0 := by linarith
    dsimp only [g]; rw [hf'p]; field_simp
  rw [hlhs, hrhs_sum, Nat.sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP lam hg hg1]

private theorem sum_divisors_fPrime_eq_f {P c : ℕ} (hP : Squarefree P) {f f' : ℕ → ℝ}
    (hf : Nat.IsMultiplicativeOnDivisors P f) (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) (hc : c ∣ P) :
    ∑ d ∈ c.divisors, f' d = f c := by
  rw [sum_divisors_eq_prod_one_add_of_isMultiplicativeOnDivisors
    (hP.squarefree_of_dvd hc) (hf'.mono_dvd hc), hf.eq_prod_primeFactors hP hc]
  exact Finset.prod_congr rfl fun p hp ↦ by
    linarith [(hf_prime p (primeFactors_subset_of_dvd hP.ne_zero hc hp)).2]

private theorem isMultiplicativeOnDivisors_mul_gcd_lcm {P m₁ m₂ : ℕ} (hP : Squarefree P)
    {f : ℕ → ℝ} (hf : Nat.IsMultiplicativeOnDivisors P f) (hm₁ : m₁ ∣ P) (hm₂ : m₂ ∣ P) :
    f (m₁.gcd m₂) * f (m₁.lcm m₂) = f m₁ * f m₂ := by
  have hm₁0 : m₁ ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hm₁
  have hm₂0 : m₂ ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hm₂
  have hgcd_pf : (m₁.gcd m₂).primeFactors = m₁.primeFactors ∩ m₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff,
      Nat.gcd_ne_zero_left hm₁0, hm₁0, hm₂0, ne_eq, not_false_eq_true, and_true]
    tauto
  have hlcm_pf : (m₁.lcm m₂).primeFactors = m₁.primeFactors ∪ m₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero hm₁0 hm₂0, hm₁0, hm₂0,
      ne_eq, not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, h⟩ ↦ (hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul m₁ m₂))).elim
      (fun h1 ↦ Or.inl ⟨hp, h1⟩) (fun h2 ↦ Or.inr ⟨hp, h2⟩),
      fun h ↦ h.elim (fun ⟨hp, h1⟩ ↦ ⟨hp, h1.trans (Nat.dvd_lcm_left m₁ m₂)⟩)
        (fun ⟨hp, h2⟩ ↦ ⟨hp, h2.trans (Nat.dvd_lcm_right m₁ m₂)⟩)⟩
  rw [hf.eq_prod_primeFactors hP ((Nat.gcd_dvd_left m₁ m₂).trans hm₁),
    hf.eq_prod_primeFactors hP (Nat.lcm_dvd hm₁ hm₂),
    hf.eq_prod_primeFactors hP hm₁, hf.eq_prod_primeFactors hP hm₂, hgcd_pf, hlcm_pf, mul_comm]
  exact Finset.prod_union_inter

/-- Selberg $\Lambda^2$ main-term quadratic form identity: for any squarefree `P`, constituent
weights `rho`, and multiplicative functions `f, f'` on divisors of `P` with `1 < f p` and
`f' p = f p - 1` on prime factors of `P`,
`∑ δ ∣ P, λ_δ / f(δ) = ∑ d ∣ P, f'(d) (∑ m ∣ P, d ∣ m, ρ_m / f(m))^2`,
where `λ = BoundingSieve.lambdaSquared rho`. -/
theorem sum_divisors_lambdaSquared_div_eq {P : ℕ} (hP : Squarefree P) (rho f f' : ℕ → ℝ)
    (hf : Nat.IsMultiplicativeOnDivisors P f) (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    ∑ δ ∈ P.divisors, BoundingSieve.lambdaSquared rho δ / f δ =
      ∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, rho m / f m) ^ 2 := by
  have hf_pos : ∀ p ∈ P.primeFactors, 0 < f p := fun p hp ↦ by linarith [(hf_prime p hp).1]
  have hterm : ∀ d ∈ P.divisors,
      f' d * (∑ m ∈ P.divisors with d ∣ m, rho m / f m) ^ 2 =
        ∑ m₁ ∈ P.divisors, ∑ m₂ ∈ P.divisors,
          if d ∣ m₁ ∧ d ∣ m₂ then f' d * ((rho m₁ / f m₁) * (rho m₂ / f m₂)) else 0 :=
    fun d _ ↦ by
      simp only [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      by_cases h1 : d ∣ m₁ <;> by_cases h2 : d ∣ m₂ <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte] <;> ring
  have hswap :
      (∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, rho m / f m) ^ 2) =
        ∑ m₁ ∈ P.divisors, ∑ m₂ ∈ P.divisors,
          (rho m₁ * rho m₂ / (f m₁ * f m₂)) * ∑ d ∈ (m₁.gcd m₂).divisors, f' d := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hm₁P := Nat.dvd_of_mem_divisors hm₁
    have hdiv_eq : P.divisors.filter (fun d ↦ d ∣ m₁ ∧ d ∣ m₂) = (m₁.gcd m₂).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hP.ne_zero,
        Nat.gcd_ne_zero_left (ne_zero_of_dvd_ne_zero hP.ne_zero hm₁P), ne_eq, not_false_eq_true,
        and_true]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.trans hm₁P, h⟩⟩
    rw [← hdiv_eq, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> [ring; simp]
  have hpair :
      (∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, rho m / f m) ^ 2) =
        ∑ p ∈ P.divisors ×ˢ P.divisors, (rho p.1 * rho p.2) / f (p.1.lcm p.2) := by
    rw [hswap, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hm₁P := Nat.dvd_of_mem_divisors hp1
    have hm₂P := Nat.dvd_of_mem_divisors hp2
    rw [sum_divisors_fPrime_eq_f hP hf hf' hf_prime ((Nat.gcd_dvd_left p.1 p.2).trans hm₁P)]
    have hm₁0 : f p.1 ≠ 0 := (isMultiplicativeOnDivisors_pos hP hf hf_pos hm₁P).ne'
    have hm₂0 : f p.2 ≠ 0 := (isMultiplicativeOnDivisors_pos hP hf hf_pos hm₂P).ne'
    have hlcm0 : f (p.1.lcm p.2) ≠ 0 :=
      (isMultiplicativeOnDivisors_pos hP hf hf_pos (Nat.lcm_dvd hm₁P hm₂P)).ne'
    have hmul := isMultiplicativeOnDivisors_mul_gcd_lcm hP hf hm₁P hm₂P
    field_simp; rw [mul_assoc, hmul]; ring
  have hmaps : ∀ p ∈ P.divisors ×ˢ P.divisors, p.1.lcm p.2 ∈ P.divisors := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr
      ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors hp1) (Nat.dvd_of_mem_divisors hp2), hP.ne_zero⟩
  rw [hpair, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have hδP := Nat.dvd_of_mem_divisors hδ
  have hδ0 : δ ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hδP
  have hfilt : (P.divisors ×ˢ P.divisors).filter (fun p ↦ p.1.lcm p.2 = δ) =
      (δ.divisors ×ˢ δ.divisors).filter (fun p ↦ p.1.lcm p.2 = δ) := by
    ext ⟨d₁, d₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
    exact ⟨fun ⟨_, hlcm⟩ ↦ ⟨⟨⟨hlcm ▸ Nat.dvd_lcm_left d₁ d₂, hδ0⟩,
      ⟨hlcm ▸ Nat.dvd_lcm_right d₁ d₂, hδ0⟩⟩, hlcm⟩,
      fun ⟨⟨⟨hd₁, _⟩, ⟨hd₂, _⟩⟩, hlcm⟩ ↦
        ⟨⟨⟨hd₁.trans hδP, hP.ne_zero⟩, ⟨hd₂.trans hδP, hP.ne_zero⟩⟩, hlcm⟩⟩
  symm
  rw [BoundingSieve.lambdaSquared_eq_sum_filter_product, ← hfilt, div_eq_mul_one_div,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2, div_eq_mul_one_div]

/-- Quadratic-divisor identity `divisorTheta (BoundingSieve.lambdaSquared rho) δ =
(divisorTheta rho δ) ^ 2` for `1 ≤ δ`. -/
theorem divisorTheta_lambdaSquared_eq_sq (rho : ℕ → ℝ) {δ : ℕ} (hδ : 1 ≤ δ) :
    divisorTheta (BoundingSieve.lambdaSquared rho) δ = divisorTheta rho δ ^ 2 := by
  rw [divisorTheta_def, divisorTheta_def, BoundingSieve.sum_divisors_lambdaSquared rho hδ]

/-- Nonnegativity `0 ≤ divisorTheta (BoundingSieve.lambdaSquared rho) δ` for all `δ`. -/
theorem divisorTheta_lambdaSquared_nonneg (rho : ℕ → ℝ) (δ : ℕ) :
    0 ≤ divisorTheta (BoundingSieve.lambdaSquared rho) δ := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · simp
  · rw [divisorTheta_lambdaSquared_eq_sq rho hδ]; exact sq_nonneg _

/-- General Selberg quadratic form identity: for any squarefree `P`, arbitrary real sequence `lam`,
and multiplicative functions `f, f'` on divisors of `P` with `1 < f p` and `f' p = f p - 1` on
prime factors of `P`,
`∑ d ∣ P, f'(d) (∑ m ∣ P, d ∣ m, λ_m / f(m))^2 =
(∏ p ∣ P, (1 - 1 / f(p))) ∑ δ ∣ P, θ_δ^2 / f'(δ)`. -/
theorem sum_mul_sq_sum_divisors_eq_prod_mul_sum_divisorTheta_sq {P : ℕ} (hP : Squarefree P)
    (lam f f' : ℕ → ℝ) (hf : Nat.IsMultiplicativeOnDivisors P f)
    (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    ∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, lam m / f m) ^ 2 =
      (∏ p ∈ P.primeFactors, (1 - 1 / f p)) *
        ∑ δ ∈ P.divisors, divisorTheta lam δ ^ 2 / f' δ := by
  rw [← sum_divisors_lambdaSquared_div_eq hP lam f f' hf hf' hf_prime,
    sum_divisors_div_eq_prod_mul_sum_divisorTheta_div hP (BoundingSieve.lambdaSquared lam)
      f f' hf hf' hf_prime]
  congr 1
  exact Finset.sum_congr rfl fun δ hδ ↦ by
    rw [divisorTheta_lambdaSquared_eq_sq lam (Nat.pos_of_mem_divisors hδ)]

/-- General Selberg quadratic form identity stated over a finite set of primes `Pset` with
`P = ∏ p ∈ Pset, p`. -/
theorem prop_selberg_general_identity (Pset : Finset ℕ) (hPset : ∀ p ∈ Pset, p.Prime)
    {P : ℕ} (hP : P = ∏ p ∈ Pset, p) (lam f f' : ℕ → ℝ)
    (hf : Nat.IsMultiplicativeOnDivisors P f) (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ Pset, 1 < f p ∧ f' p = f p - 1) :
    ∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, lam m / f m) ^ 2 =
      (∏ p ∈ Pset, (1 - 1 / f p)) *
        ∑ δ ∈ P.divisors, divisorTheta lam δ ^ 2 / f' δ := by
  have hP_sq : Squarefree P := by
    rw [hP]
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hPset p hp) (hPset q hq)).mpr hpq))
      fun p hp ↦ (hPset p hp).squarefree
  have hP_pf : P.primeFactors = Pset := hP ▸ Nat.primeFactors_prod hPset
  rw [← hP_pf]
  exact sum_mul_sq_sum_divisors_eq_prod_mul_sum_divisorTheta_sq hP_sq lam f f' hf hf'
    fun p hp ↦ hf_prime p (hP_pf ▸ hp)

/-- Selberg $\Lambda^2$ quadratic-to-$\theta_\delta$ identity:
`∑ d ∣ P, f'(d) (∑ m ∣ P, d ∣ m, ρ_m / f(m))^2 =
(∏ p ∣ P, (1 - 1 / f(p))) ∑ δ ∣ P, θ_δ(Λ^2) / f'(δ)`. -/
theorem selberg_lambdaSquared_quadForm_eq_prod_mul_sum_divisorTheta {P : ℕ} (hP : Squarefree P)
    (rho f f' : ℕ → ℝ) (hf : Nat.IsMultiplicativeOnDivisors P f)
    (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    ∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, rho m / f m) ^ 2 =
      (∏ p ∈ P.primeFactors, (1 - 1 / f p)) *
        ∑ δ ∈ P.divisors, divisorTheta (BoundingSieve.lambdaSquared rho) δ / f' δ := by
  rw [← sum_divisors_lambdaSquared_div_eq hP rho f f' hf hf' hf_prime]
  exact sum_divisors_div_eq_prod_mul_sum_divisorTheta_div hP (BoundingSieve.lambdaSquared rho)
    f f' hf hf' hf_prime

/-! ### Selberg Identity `(2.3)` and Remark Identity for $W$ -/

/-- Selberg's quadratic identity for `sieveQuadraticU` on any squarefree modulus `P`. -/
theorem sieveQuadraticU_eq_prod_mul_sum_divisorTheta_sq {P : ℕ} (hP : Squarefree P)
    (lam : ℕ → ℝ) :
    sieveQuadraticU P lam =
      (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) *
        ∑ δ ∈ P.divisors, divisorTheta lam δ ^ 2 / (δ.totient : ℝ) := by
  rw [sieveQuadraticU_def]
  refine sum_mul_sq_sum_divisors_eq_prod_mul_sum_divisorTheta_sq hP lam
    (fun m : ℕ ↦ (m : ℝ)) (fun m : ℕ ↦ (m.totient : ℝ))
    (isMultiplicativeOnDivisors_natCast P) (isMultiplicativeOnDivisors_totient_cast P)
    fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact ⟨by exact_mod_cast hpp.one_lt,
    by rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]⟩

/-- Selberg's quadratic identity for `sieveQuadraticU` specialized to `P = sieveProd Pset z`. -/
theorem sieveQuadraticU_sieveProd_eq (Pset : Set ℕ) (z : ℝ) (lam : ℕ → ℝ) :
    sieveQuadraticU (sieveProd Pset z) lam =
      (∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ))) *
        ∑ δ ∈ (sieveProd Pset z).divisors, divisorTheta lam δ ^ 2 / (δ.totient : ℝ) := by
  rw [← primeFactors_sieveProd Pset z]
  exact sieveQuadraticU_eq_prod_mul_sum_divisorTheta_sq (squarefree_sieveProd Pset z) lam

/-- Shifted-divisor identity decomposing `sieveQuadraticW` into totient quadratic forms on any
squarefree modulus `P`. -/
theorem sieveQuadraticW_eq_prod_mul_sum_shiftedDivisorTheta_sq {P : ℕ} (hP : Squarefree P)
    (lam : ℕ → ℝ) :
    sieveQuadraticW P lam =
      (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) *
        ∑ α ∈ P.divisors, (1 / ((α : ℝ) * (α.totient : ℝ))) *
          ∑ δ ∈ (P / α).divisors, shiftedDivisorTheta lam α δ ^ 2 / (δ.totient : ℝ) := by
  rw [sieveQuadraticW_def]
  let F : ℕ → ℝ := fun d ↦ (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) ^ 2
  have hsum_d :
      ∑ d ∈ P.divisors, (d : ℝ) * F d =
        ∑ α ∈ P.divisors, ∑ d' ∈ (P / α).divisors, (d'.totient : ℝ) * F (α * d') := by
    have htot : ∀ d ∈ P.divisors, (d : ℝ) * F d =
        ∑ d' ∈ d.divisors, (d'.totient : ℝ) * F d := fun d _ ↦ by
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast (Nat.sum_totient d).symm
    rw [Finset.sum_congr rfl htot, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 / x.2, x.2⟩) (fun y ↦ ⟨y.1 * y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      have hdP := Nat.dvd_of_mem_divisors hx1
      have hq_mul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx2)
      have hqP : x.1 / x.2 ∣ P := (hq_mul ▸ dvd_mul_right _ _).trans hdP
      have hq_ne : P / (x.1 / x.2) ≠ 0 :=
        fun h0 ↦ hP.ne_zero (by rw [← Nat.mul_div_cancel' hqP, h0, mul_zero])
      exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hqP, hP.ne_zero⟩,
        Nat.mem_divisors.mpr ⟨Nat.dvd_div_of_mul_dvd (hq_mul.symm ▸ hdP), hq_ne⟩⟩
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hy1, hy2⟩
      have hmulP : y.1 * y.2 ∣ P := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hy1)) ▸
        mul_dvd_mul_left y.1 (Nat.dvd_of_mem_divisors hy2)
      exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hmulP, hP.ne_zero⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left y.2 y.1, ne_zero_of_dvd_ne_zero hP.ne_zero hmulP⟩⟩
    · exact fun x hx ↦ Sigma.ext
        (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2)) (by simp)
    · exact fun y hy ↦
        Sigma.ext (Nat.mul_div_cancel y.1 (Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hy).2))
          (by simp)
    · exact fun x hx ↦ by
        dsimp only; rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2)]
  have hinner : ∀ α ∈ P.divisors,
      (∑ d' ∈ (P / α).divisors, (d'.totient : ℝ) * F (α * d')) =
        (1 / (α : ℝ) ^ 2) * sieveQuadraticU (P / α) (fun m' ↦ lam (m' * α)) := by
    intro α hα
    have hαP := Nat.dvd_of_mem_divisors hα
    have hα0 : α ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hαP
    have hα_prod := Nat.mul_div_cancel' hαP
    have hQ0 : P / α ≠ 0 := fun h0 ↦ hP.ne_zero (by rw [← hα_prod, h0, mul_zero])
    rw [sieveQuadraticU_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    have hsub : P.divisors.filter (fun m ↦ (α * d') ∣ m) =
        ((P / α).divisors.filter (fun m' ↦ d' ∣ m')).image (fun m' ↦ m' * α) := by
      ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]; constructor
      · intro ⟨⟨hmP, _⟩, hadm⟩
        have hαm : α ∣ m := (dvd_mul_right α d').trans hadm
        exact ⟨m / α, ⟨⟨(mul_dvd_mul_iff_left hα0).mp
          (by rwa [Nat.mul_div_cancel' hαm, hα_prod]), hQ0⟩,
          (mul_dvd_mul_iff_left hα0).mp (by rwa [Nat.mul_div_cancel' hαm])⟩,
          Nat.div_mul_cancel hαm⟩
      · rintro ⟨m', ⟨⟨hm'Q, _⟩, hd'm'⟩, rfl⟩
        have hm'αP : m' * α ∣ P := by
          have h := mul_dvd_mul_right hm'Q α; rwa [mul_comm (P / α) α, hα_prod] at h
        exact ⟨⟨hm'αP, hP.ne_zero⟩, mul_comm m' α ▸ mul_dvd_mul_left α hd'm'⟩
    have hsum_m : (∑ m ∈ P.divisors with (α * d') ∣ m, lam m / (m : ℝ)) =
        (1 / (α : ℝ)) * ∑ m' ∈ (P / α).divisors with d' ∣ m', lam (m' * α) / (m' : ℝ) := by
      rw [hsub, Finset.sum_image (fun a _ b _ h ↦ mul_right_cancel₀ hα0 h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ by
        have hαR : (α : ℝ) ≠ 0 := by exact_mod_cast hα0
        rw [Nat.cast_mul]; field_simp
    dsimp only [F]; rw [hsum_m, mul_pow, one_div, inv_pow, ← one_div]; ring
  rw [hsum_d, Finset.sum_congr rfl hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαP := Nat.dvd_of_mem_divisors hα
  have hα0 : α ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hαP
  have hcop : α.Coprime (P / α) :=
    (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' hαP).symm ▸ hP)).1
  have hpf_split :
      (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) =
        (∏ p ∈ α.primeFactors, (1 - 1 / (p : ℝ))) *
          ∏ p ∈ (P / α).primeFactors, (1 - 1 / (p : ℝ)) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hαP]
    rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  have htheta : ∀ δ : ℕ,
      divisorTheta (fun m' ↦ lam (m' * α)) δ = shiftedDivisorTheta lam α δ :=
    fun δ ↦ by rw [divisorTheta_def, shiftedDivisorTheta_def]
  rw [sieveQuadraticU_eq_prod_mul_sum_divisorTheta_sq
    (hP.squarefree_of_dvd (Nat.div_dvd_of_dvd hαP)) (fun m' ↦ lam (m' * α))]
  simp_rw [htheta]
  rw [hpf_split, prod_one_sub_inv_totient_eq_div (hP.squarefree_of_dvd hαP)]
  have hαR : (α : ℝ) ≠ 0 := by exact_mod_cast hα0
  have hφR : (α.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hα0)).ne'
  field_simp

/-- Shifted-divisor identity for `sieveQuadraticW` specialized to `P = sieveProd Pset z`. -/
theorem sieveQuadraticW_sieveProd_eq (Pset : Set ℕ) (z : ℝ) (lam : ℕ → ℝ) :
    sieveQuadraticW (sieveProd Pset z) lam =
      (∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ))) *
        ∑ α ∈ (sieveProd Pset z).divisors, (1 / ((α : ℝ) * (α.totient : ℝ))) *
          ∑ δ ∈ (sieveProd Pset z / α).divisors,
            shiftedDivisorTheta lam α δ ^ 2 / (δ.totient : ℝ) := by
  rw [← primeFactors_sieveProd Pset z]
  exact sieveQuadraticW_eq_prod_mul_sum_shiftedDivisorTheta_sq (squarefree_sieveProd Pset z) lam

/-! ### Inequalities `(2.4)` and `(2.5)` -/

/-- Divisor bound on $\theta_\delta^2$: if `|λ_d| ≤ 1` for all `d ∣ δ`, then
`θ_δ^2 ≤ τ(δ) |θ_δ|`. -/
theorem divisorTheta_sq_le_tau_mul_abs {lam : ℕ → ℝ} {δ : ℕ}
    (hlam : ∀ d ∈ δ.divisors, |lam d| ≤ 1) :
    divisorTheta lam δ ^ 2 ≤ (tauK 2 δ : ℝ) * |divisorTheta lam δ| := by
  rw [← sq_abs (divisorTheta lam δ), sq, tauK_two_eq_card_divisors]
  exact mul_le_mul_of_nonneg_right (abs_divisorTheta_le_card_divisors hlam) (abs_nonneg _)

/-- Totient-weighted upper bound on $\sum \theta_\delta^2 / \varphi(\delta)$: for squarefree `P`
and `|λ_d| ≤ 1` for all `d ∣ P`,
`∑ δ ∣ P, θ_δ^2 / φ(δ) ≤ ∑ δ ∣ P, |θ_δ| (τ(δ) / δ) ∏_{p ∣ δ} (1 + 1 / (p - 1))`. -/
theorem sum_divisorTheta_sq_div_totient_le {P : ℕ} (hP : Squarefree P) {lam : ℕ → ℝ}
    (hlam : ∀ d ∈ P.divisors, |lam d| ≤ 1) :
    ∑ δ ∈ P.divisors, divisorTheta lam δ ^ 2 / (δ.totient : ℝ) ≤
      ∑ δ ∈ P.divisors,
        |divisorTheta lam δ| * ((tauK 2 δ : ℝ) / (δ : ℝ)) *
          ∏ p ∈ δ.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  refine Finset.sum_le_sum fun δ hδ ↦ ?_
  have hδP := Nat.dvd_of_mem_divisors hδ
  have hδ_sq := hP.squarefree_of_dvd hδP
  have hδ_pos := Nat.pos_of_mem_divisors hδ
  have hφ_pos : (0 : ℝ) < δ.totient := by exact_mod_cast Nat.totient_pos.mpr hδ_pos
  have hbound : divisorTheta lam δ ^ 2 / (δ.totient : ℝ) ≤
      ((tauK 2 δ : ℝ) * |divisorTheta lam δ|) / (δ.totient : ℝ) :=
    div_le_div_of_nonneg_right (divisorTheta_sq_le_tau_mul_abs
      fun d hd ↦ hlam d (Nat.divisors_subset_of_dvd hP.ne_zero hδP hd)) hφ_pos.le
  have hprod_tot :
      (δ : ℝ) / (δ.totient : ℝ) = ∏ p ∈ δ.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [← sum_divisors_inv_totient_eq_div hδ_sq,
      sum_divisors_inv_eq_prod_of_isMultiplicativeOnDivisors hδ_sq
        (isMultiplicativeOnDivisors_totient_cast δ)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  have hδR : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ_pos.ne'
  have hφR : (δ.totient : ℝ) ≠ 0 := hφ_pos.ne'
  refine hbound.trans_eq ?_
  rw [← hprod_tot]
  field_simp

/-! ### Selberg $\Lambda^2$ Combinatorial Bounds `(2.6)`–`(2.9)` -/

/-- Divisor-restricted bound `|λ_d| ≤ τ_3(d)` for `λ = BoundingSieve.lambdaSquared rho`
when `|ρ_m| ≤ 1` for all `m ∣ d`. -/
theorem abs_lambdaSquared_le_tauThree_of_dvd {rho : ℕ → ℝ} {d : ℕ}
    (hrho : ∀ m : ℕ, m ∣ d → |rho m| ≤ 1) :
    |BoundingSieve.lambdaSquared rho d| ≤ (tauK 3 d : ℝ) := by
  rw [BoundingSieve.lambdaSquared_eq_sum_filter_product, tauK_three_eq_tauThree]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p ↦ p.1.lcm p.2 = d),
      |rho p.1 * rho p.2| ≤
      ∑ _p ∈ (d.divisors ×ˢ d.divisors).filter (fun p ↦ p.1.lcm p.2 = d), (1 : ℝ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    rw [abs_mul]
    calc |rho p.1| * |rho p.2|
        ≤ 1 * 1 := mul_le_mul (hrho p.1 (Nat.dvd_of_mem_divisors hp1))
          (hrho p.2 (Nat.dvd_of_mem_divisors hp2)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine hterm.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.card_divisors_lcm_le_tauThree d

/-- Divisor bound `|λ_d| ≤ τ_3(d)` for Selberg $\Lambda^2$ weights when `|ρ_m| ≤ 1` for all `m`. -/
theorem abs_lambdaSquared_le_tauThree {rho : ℕ → ℝ} (hrho : ∀ m : ℕ, |rho m| ≤ 1) (d : ℕ) :
    |BoundingSieve.lambdaSquared rho d| ≤ (tauK 3 d : ℝ) :=
  abs_lambdaSquared_le_tauThree_of_dvd fun m _ ↦ hrho m

/-- Squarefree bound `|λ_d| ≤ 3^{ω(d)}` for Selberg $\Lambda^2$ weights when `|ρ_m| ≤ 1` for all
`m ∣ d`. -/
theorem abs_lambdaSquared_le_three_pow_of_squarefree_of_dvd {rho : ℕ → ℝ} {d : ℕ}
    (hd : Squarefree d) (hrho : ∀ m : ℕ, m ∣ d → |rho m| ≤ 1) :
    |BoundingSieve.lambdaSquared rho d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  have h := abs_lambdaSquared_le_tauThree_of_dvd hrho
  rw [tauK_three_eq_tauThree, Nat.tauThree_eq_three_pow_of_squarefree hd] at h
  exact_mod_cast h

/-- Squarefree bound `|λ_d| ≤ 3^{ω(d)}` for Selberg $\Lambda^2$ weights when `|ρ_m| ≤ 1` for all
`m`. -/
theorem abs_lambdaSquared_le_three_pow_of_squarefree {rho : ℕ → ℝ} (hrho : ∀ m : ℕ, |rho m| ≤ 1)
    {d : ℕ} (hd : Squarefree d) :
    |BoundingSieve.lambdaSquared rho d| ≤ (3 : ℝ) ^ d.primeFactors.card :=
  abs_lambdaSquared_le_three_pow_of_squarefree_of_dvd hd fun m _ ↦ hrho m

/-- Selberg $\Lambda^2$ weights satisfy `SatisfiesDivisorBound D 3` when `ρ_1 = 1` and
`|ρ_d| ≤ 1` for all `d`. -/
theorem lambdaSquared_satisfiesDivisorBound_three (D : ℝ) {rho : ℕ → ℝ} (hrho1 : rho 1 = 1)
    (hrho : ∀ d : ℕ, |rho d| ≤ 1) :
    SatisfiesDivisorBound D 3 (BoundingSieve.lambdaSquared rho) := by
  rw [satisfiesDivisorBound_iff]
  exact ⟨by rw [BoundingSieve.lambdaSquared_one, hrho1, one_pow],
    fun d _ _ ↦ abs_lambdaSquared_le_tauThree hrho d⟩

/-- Upper bound `θ_m(Λ^2) ≤ ∑_{d ∣ m} 3^{ω(d)}` for squarefree `m` when `|ρ_d| ≤ 1` for all
`d ∣ m`. -/
theorem divisorTheta_lambdaSquared_le_sum_three_pow {rho : ℕ → ℝ} {m : ℕ} (hm : Squarefree m)
    (hrho : ∀ d : ℕ, d ∣ m → |rho d| ≤ 1) :
    divisorTheta (BoundingSieve.lambdaSquared rho) m ≤
      ∑ d ∈ m.divisors, (3 : ℝ) ^ d.primeFactors.card := by
  rw [divisorTheta_def]
  refine Finset.sum_le_sum fun d hd ↦ (le_abs_self _).trans ?_
  have hdm := Nat.dvd_of_mem_divisors hd
  exact abs_lambdaSquared_le_three_pow_of_squarefree_of_dvd (hm.squarefree_of_dvd hdm)
    fun a ha ↦ hrho a (ha.trans hdm)

/-- Binomial expansion of `∑_{d ∣ m} 3^{ω(d)}` for squarefree `m`. -/
theorem sum_divisors_three_pow_eq_sum_choose {m : ℕ} (hm : Squarefree m) :
    ∑ d ∈ m.divisors, (3 : ℝ) ^ d.primeFactors.card =
      ∑ j ∈ Finset.range (m.primeFactors.card + 1),
        (Nat.choose m.primeFactors.card j : ℝ) * (3 : ℝ) ^ j := by
  have hpow : ∑ d ∈ m.divisors, (3 : ℝ) ^ d.primeFactors.card =
      ∑ s ∈ m.primeFactors.powerset, (3 : ℝ) ^ s.card := by
    refine Finset.sum_nbij' (fun d ↦ d.primeFactors) (fun s ↦ ∏ p ∈ s, p) ?_ ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · exact fun d hd ↦ Finset.mem_powerset.mpr
        (primeFactors_subset_of_dvd hm.ne_zero (Nat.dvd_of_mem_divisors hd))
    · intro s hs
      exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset s m.primeFactors _
        (Finset.mem_powerset.mp hs)).trans (Nat.prod_primeFactors_of_squarefree hm).dvd,
        hm.ne_zero⟩
    · exact fun d hd ↦
        Nat.prod_primeFactors_of_squarefree (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
    · exact fun s hs ↦ Nat.primeFactors_prod fun p hp ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  have hmaps : ∀ s ∈ m.primeFactors.powerset, s.card ∈ Finset.range (m.primeFactors.card + 1) :=
    fun s hs ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hs)))
  rw [hpow, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : m.primeFactors.powerset.filter (fun s ↦ s.card = j) =
      m.primeFactors.powersetCard j := by
    ext s; rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powerset]
  rw [hfilt, Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Binomial evaluation `∑_{j=0}^{ω(m)} C(ω(m), j) 3^j = τ(m)^2` for squarefree `m`. -/
theorem sum_choose_mul_three_pow_eq_tau_sq {m : ℕ} (hm : Squarefree m) :
    ∑ j ∈ Finset.range (m.primeFactors.card + 1),
      (Nat.choose m.primeFactors.card j : ℝ) * (3 : ℝ) ^ j = (tauK 2 m : ℝ) ^ 2 := by
  have hbin := add_pow (3 : ℝ) (1 : ℝ) m.primeFactors.card
  simp only [one_pow, mul_one] at hbin
  have hsum_eq : ∑ j ∈ Finset.range (m.primeFactors.card + 1),
      (Nat.choose m.primeFactors.card j : ℝ) * (3 : ℝ) ^ j = (3 + 1 : ℝ) ^ m.primeFactors.card :=
    hbin ▸ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, show (3 + 1 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul,
    tauK_eq_pow_card_primeFactors_of_squarefree 2 hm]
  push_cast; rfl

/-- Combinatorial upper bound `θ_m(Λ^2) ≤ τ(m)^2` for squarefree `m` when `|ρ_d| ≤ 1` for all
`d ∣ m`. -/
theorem divisorTheta_lambdaSquared_le_tau_sq {rho : ℕ → ℝ} {m : ℕ} (hm : Squarefree m)
    (hrho : ∀ d : ℕ, d ∣ m → |rho d| ≤ 1) :
    divisorTheta (BoundingSieve.lambdaSquared rho) m ≤ (tauK 2 m : ℝ) ^ 2 :=
  (divisorTheta_lambdaSquared_le_sum_three_pow hm hrho).trans_eq
    ((sum_divisors_three_pow_eq_sum_choose hm).trans (sum_choose_mul_three_pow_eq_tau_sq hm))

/-- Quadratic upper bound `θ_m(Λ^2)^2 ≤ τ(m)^2 θ_m(Λ^2)` for squarefree `m` when `|ρ_d| ≤ 1`
for all `d ∣ m`. -/
theorem divisorTheta_lambdaSquared_sq_le {rho : ℕ → ℝ} {m : ℕ} (hm : Squarefree m)
    (hrho : ∀ d : ℕ, d ∣ m → |rho d| ≤ 1) :
    divisorTheta (BoundingSieve.lambdaSquared rho) m ^ 2 ≤
      (tauK 2 m : ℝ) ^ 2 * divisorTheta (BoundingSieve.lambdaSquared rho) m := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (divisorTheta_lambdaSquared_le_tau_sq hm hrho)
    (divisorTheta_lambdaSquared_nonneg rho m)

private theorem one_le_selbergOptRhoDen {P : ℕ} (hP : Squarefree P) {y : ℝ} (hy : 1 ≤ y)
    {f f' : ℕ → ℝ} (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    1 ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ := by
  have hf'_pos : ∀ p ∈ P.primeFactors, 0 < f' p := fun p hp ↦ by
    obtain ⟨hfp, hf'p⟩ := hf_prime p hp; linarith
  have h1_mem : 1 ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y) := by
    simp only [Finset.mem_filter, Nat.mem_divisors, one_dvd, hP.ne_zero, ne_eq,
      not_false_eq_true, and_true, Nat.cast_one]
    exact ⟨trivial, hy⟩
  calc (1 : ℝ) = 1 / f' 1 := by rw [hf'.1, div_one]
    _ ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ :=
      Finset.single_le_sum (fun δ hδ ↦ (div_pos one_pos
        (isMultiplicativeOnDivisors_pos hP hf' hf'_pos
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hδ).1))).le) h1_mem

/-- Normalization `selbergOptRho P y f' f 1 = 1` for squarefree `P`, `1 ≤ y`, and multiplicative
`f, f'` satisfying `1 < f p` and `f' p = f p - 1` on `P.primeFactors`. -/
theorem selbergOptRho_one_of_isMultiplicativeOnDivisors {P : ℕ} (hP : Squarefree P) {y : ℝ}
    (hy : 1 ≤ y) {f f' : ℕ → ℝ} (hf : Nat.IsMultiplicativeOnDivisors P f)
    (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    selbergOptRho P y f' f 1 = 1 :=
  selbergOptRho_one hy
    (lt_of_lt_of_le zero_lt_one (one_le_selbergOptRhoDen hP hy hf' hf_prime)).ne' hf.1

private theorem f_mul_sum_filter_dvd_inv_le {P : ℕ} (hP : Squarefree P) (y : ℝ) {f f' : ℕ → ℝ}
    (hf : Nat.IsMultiplicativeOnDivisors P f) (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) {d : ℕ} (hd : d ∣ P) :
    f d * (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ d ∣ δ), 1 / f' δ) ≤
      ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP.ne_zero hd
  have hf'_pos : ∀ p ∈ P.primeFactors, 0 < f' p := fun p hp ↦ by
    obtain ⟨hfp, hf'p⟩ := hf_prime p hp; linarith
  let Q := P / d
  have hQd : d * Q = P := Nat.mul_div_cancel' hd
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP.ne_zero (by rw [← hQd, h0, mul_zero])
  have hcop_P : d.Coprime Q := (Nat.squarefree_mul_iff.mp (hQd.symm ▸ hP)).1
  have hsub : P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ d ∣ δ) =
      (Q.divisors.filter (fun r : ℕ ↦ ((d * r : ℕ) : ℝ) ≤ y)).image (d * ·) := by
    ext δ; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]; constructor
    · intro ⟨⟨hδP, _⟩, hδy, hdδ⟩
      exact ⟨δ / d, ⟨⟨(mul_dvd_mul_iff_left hd0).mp
        (by rwa [Nat.mul_div_cancel' hdδ, hQd]), hQ0⟩, by rwa [Nat.mul_div_cancel' hdδ]⟩,
        Nat.mul_div_cancel' hdδ⟩
    · rintro ⟨r, ⟨⟨hr, _⟩, hdr⟩, rfl⟩
      exact ⟨⟨hQd ▸ mul_dvd_mul_left d hr, hP.ne_zero⟩, hdr, dvd_mul_right d r⟩
  have hfac :
      (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ d ∣ δ), 1 / f' δ) =
        (1 / f' d) * ∑ r ∈ Q.divisors.filter (fun r : ℕ ↦ ((d * r : ℕ) : ℝ) ≤ y), 1 / f' r := by
    rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hd0 hab), Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have hrQ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
      rw [hf'.2 hd (hrQ.trans (Nat.div_dvd_of_dvd hd)) (hcop_P.coprime_dvd_right hrQ),
        one_div_mul_one_div]
  have hf_eq : f d * (1 / f' d) = ∑ k ∈ d.divisors, 1 / f' k := by
    rw [sum_divisors_inv_eq_prod_of_isMultiplicativeOnDivisors (hP.squarefree_of_dvd hd)
      (hf'.mono_dvd hd), hf.eq_prod_primeFactors hP hd, hf'.eq_prod_primeFactors hP hd,
      mul_one_div, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp ↦ (one_add_inv_eq_div_of_sub_one
      (hf_prime p (primeFactors_subset_of_dvd hP.ne_zero hd hp)).1
      (hf_prime p (primeFactors_subset_of_dvd hP.ne_zero hd hp)).2).symm
  rw [hfac, ← mul_assoc, hf_eq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
      ↑(d.divisors ×ˢ Q.divisors.filter (fun r : ℕ ↦ ((d * r : ℕ) : ℝ) ≤ y)) := by
    intro x hx y' hy' hxy; dsimp only at hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy') with ⟨hy1, hy2⟩
    have hgcd : ∀ a b : ℕ, a ∈ d.divisors →
        b ∈ Q.divisors.filter (fun r ↦ ((d * r : ℕ) : ℝ) ≤ y) → a = d.gcd (a * b) :=
      fun a b ha hb ↦ by
        rw [(hcop_P.coprime_dvd_right
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1)).symm.gcd_mul_right_cancel_right,
          Nat.gcd_eq_right (Nat.dvd_of_mem_divisors ha)]
    have hx1_eq : x.1 = y'.1 := by rw [hgcd x.1 x.2 hx1 hx2, hgcd y'.1 y'.2 hy1 hy2, hxy]
    exact Prod.ext hx1_eq (mul_left_cancel₀ (Nat.pos_of_mem_divisors hx1).ne' (hx1_eq ▸ hxy))
  have hprod_eq :
      ∑ x ∈ d.divisors ×ˢ Q.divisors.filter (fun r : ℕ ↦ ((d * r : ℕ) : ℝ) ≤ y),
        (1 / f' x.1) * (1 / f' x.2) =
      ∑ x ∈ d.divisors ×ˢ Q.divisors.filter (fun r : ℕ ↦ ((d * r : ℕ) : ℝ) ≤ y),
        1 / f' (x.1 * x.2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    have hx1d := Nat.dvd_of_mem_divisors hx1
    have hx2Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1
    rw [hf'.2 (hx1d.trans hd) (hx2Q.trans (Nat.div_dvd_of_dvd hd))
      ((hcop_P.coprime_dvd_left hx1d).coprime_dvd_right hx2Q), one_div_mul_one_div]
  rw [hprod_eq, ← Finset.sum_image (f := fun δ ↦ 1 / f' δ) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun δ hδ ↦ ?_) fun δ hδ _ ↦
    (div_pos one_pos (isMultiplicativeOnDivisors_pos hP hf' hf'_pos
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hδ).1))).le
  rcases Finset.mem_image.mp hδ with ⟨⟨k, r⟩, hkr, rfl⟩
  rcases Finset.mem_product.mp hkr with ⟨hk, hr⟩
  have hkd := Nat.dvd_of_mem_divisors hk
  have hkr_le : ((k * r : ℕ) : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right r (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hkd)
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hQd ▸ mul_dvd_mul hkd (Nat.dvd_of_mem_divisors
      (Finset.mem_filter.mp hr).1), hP.ne_zero⟩, hkr_le.trans (Finset.mem_filter.mp hr).2⟩

/-- Uniform constituent bound `|ρ_d| ≤ 1` for `selbergOptRho P y f' f` when `P` is squarefree and
`1 ≤ y`. -/
theorem abs_selbergOptRho_le_one {P : ℕ} (hP : Squarefree P) {y : ℝ} (hy : 1 ≤ y)
    {f f' : ℕ → ℝ} (hf : Nat.IsMultiplicativeOnDivisors P f)
    (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) (d : ℕ) :
    |selbergOptRho P y f' f d| ≤ 1 := by
  rw [selbergOptRho_def]
  split_ifs with hd
  · have hdP := hd.1
    have hf_pos : ∀ p ∈ P.primeFactors, 0 < f p := fun p hp ↦ by linarith [(hf_prime p hp).1]
    have hf'_pos : ∀ p ∈ P.primeFactors, 0 < f' p := fun p hp ↦ by
      obtain ⟨hfp, hf'p⟩ := hf_prime p hp; linarith
    have hden_pos : 0 < ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ :=
      lt_of_lt_of_le zero_lt_one (one_le_selbergOptRhoDen hP hy hf' hf_prime)
    have hnum_nn : 0 ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ d ∣ δ), 1 / f' δ :=
      Finset.sum_nonneg fun δ hδ ↦ (div_pos one_pos (isMultiplicativeOnDivisors_pos hP hf' hf'_pos
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hδ).1))).le
    have hmu : |(μ d : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hP.squarefree_of_dvd hdP),
        Int.cast_one]
    have hfd_pos := isMultiplicativeOnDivisors_pos hP hf hf_pos hdP
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hfd_pos, abs_of_nonneg hnum_nn,
      abs_of_pos hden_pos, mul_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul hmu
      (f_mul_sum_filter_dvd_inv_le hP y hf hf' hf_prime hdP)
      (mul_nonneg hfd_pos.le hnum_nn) zero_le_one) hden_pos.le).trans_eq
      (by rw [one_mul, div_self hden_pos.ne'])
  · simp

/-- Exact quadratic-form evaluation for the optimal Selberg $\Lambda^2$ constituents:
`∑ d ∣ P, f'(d) (∑ m ∣ P, d ∣ m, ρ_m / f(m))^2 = (∑ δ ∣ P, δ ≤ y, 1 / f'(δ))⁻¹`. -/
theorem sum_mul_sq_selbergOptRho_eq_inv {P : ℕ} (hP : Squarefree P) {y : ℝ} (hy : 1 ≤ y)
    {f f' : ℕ → ℝ} (hf : Nat.IsMultiplicativeOnDivisors P f)
    (hf' : Nat.IsMultiplicativeOnDivisors P f')
    (hf_prime : ∀ p ∈ P.primeFactors, 1 < f p ∧ f' p = f p - 1) :
    ∑ d ∈ P.divisors, f' d * (∑ m ∈ P.divisors with d ∣ m, selbergOptRho P y f' f m / f m) ^ 2 =
      (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ)⁻¹ := by
  let V : ℝ := ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ
  have hV0 : V ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_selbergOptRhoDen hP hy hf' hf_prime)).ne'
  have hf_pos : ∀ p ∈ P.primeFactors, 0 < f p := fun p hp ↦ by linarith [(hf_prime p hp).1]
  have hf'_pos : ∀ p ∈ P.primeFactors, 0 < f' p := fun p hp ↦ by
    obtain ⟨hfp, hf'p⟩ := hf_prime p hp; linarith
  have hrew : ∀ m ∈ P.divisors, selbergOptRho P y f' f m / f m =
      ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y),
        if m ∣ δ then (μ m : ℝ) / (V * f' δ) else 0 := by
    intro m hm
    have hmP := Nat.dvd_of_mem_divisors hm
    have hfm0 : f m ≠ 0 := (isMultiplicativeOnDivisors_pos hP hf hf_pos hmP).ne'
    rw [selbergOptRho_def]
    by_cases hmy : (m : ℝ) ≤ y
    · simp only [hmP, hmy, and_self, ↓reduceIte]
      have hfilt : P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ m ∣ δ) =
          (P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y)).filter (fun δ ↦ m ∣ δ) := by
        ext δ; simp only [Finset.mem_filter]; tauto
      rw [show (μ m : ℝ) * f m *
          (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ m ∣ δ), 1 / f' δ) / V / f m =
          ((μ m : ℝ) / V) * ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ m ∣ δ),
            1 / f' δ by field_simp, Finset.mul_sum, hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun δ _ ↦ by split_ifs <;> ring
    · simp only [hmP, hmy, and_false, ↓reduceIte, zero_div]
      refine (Finset.sum_eq_zero fun δ hδ ↦ ?_).symm
      rcases Finset.mem_filter.mp hδ with ⟨hδP, hδy⟩
      have hnot : ¬ m ∣ δ := fun hmδ ↦ hmy <| (show (m : ℝ) ≤ δ by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hδP) hmδ).trans hδy
      simp [hnot]
  have hinner : ∀ d ∈ P.divisors,
      (∑ m ∈ P.divisors with d ∣ m, selbergOptRho P y f' f m / f m) =
        if (d : ℝ) ≤ y then (μ d : ℝ) / (V * f' d) else 0 := fun d hd ↦ by
    have hrew' : ∀ m ∈ P.divisors,
        (if d ∣ m then selbergOptRho P y f' f m / f m else 0) =
          ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y),
            if d ∣ m ∧ m ∣ δ then (μ m : ℝ) / (V * f' δ) else 0 := fun m hm ↦ by
      by_cases hdm : d ∣ m
      · simp only [hdm, ↓reduceIte, true_and]; exact hrew m hm
      · simp [hdm]
    rw [Finset.sum_filter, Finset.sum_congr rfl hrew', Finset.sum_comm]
    have hswap : (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y),
        ∑ m ∈ P.divisors, if d ∣ m ∧ m ∣ δ then (μ m : ℝ) / (V * f' δ) else 0) =
        ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y),
          (1 / (V * f' δ)) * ∑ m ∈ P.divisors, if d ∣ m ∧ m ∣ δ then (μ m : ℝ) else 0 :=
      Finset.sum_congr rfl fun δ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    have hmoeb : ∀ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y),
        (1 / (V * f' δ)) * ∑ m ∈ P.divisors, (if d ∣ m ∧ m ∣ δ then (μ m : ℝ) else 0) =
          if δ = d then (μ d : ℝ) / (V * f' d) else 0 := fun δ hδ ↦ by
      rw [ArithmeticFunction.sum_moebius_divisors_dvd_dvd hP (Finset.mem_filter.mp hδ).1]
      split_ifs with hδd <;> [subst hδd; skip] <;> ring
    rw [hswap, Finset.sum_congr rfl hmoeb, Finset.sum_ite_eq']
    simp [hd]
  have houter : ∀ d ∈ P.divisors,
      f' d * (∑ m ∈ P.divisors with d ∣ m, selbergOptRho P y f' f m / f m) ^ 2 =
        if (d : ℝ) ≤ y then (1 / V ^ 2) * (1 / f' d) else 0 := fun d hd ↦ by
    rw [hinner d hd]
    split_ifs with hdy
    · have hdP := Nat.dvd_of_mem_divisors hd
      have hf'd0 : f' d ≠ 0 := (isMultiplicativeOnDivisors_pos hP hf' hf'_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree (hP.squarefree_of_dvd hdP),
          Int.cast_one, one_pow]
      calc f' d * ((μ d : ℝ) / (V * f' d)) ^ 2
          = f' d * (1 / (V ^ 2 * f' d ^ 2)) := by rw [div_pow, mul_pow, hmu]
        _ = (1 / V ^ 2) * (1 / f' d) := by field_simp
    · simp
  rw [Finset.sum_congr rfl houter, ← Finset.sum_filter, ← Finset.mul_sum]
  change (1 / V ^ 2) * V = V⁻¹
  field_simp

/-- Uniform bound `|ρ_d| ≤ 1` for `selbergOptRho` with trial functions `selbergTrialF` and
`selbergTrialFPrime`. -/
theorem abs_selbergOptRho_selbergTrialF_le_one {P : ℕ} (hP : Squarefree P) {y : ℝ} (hy : 1 ≤ y)
    (d : ℕ) : |selbergOptRho P y selbergTrialFPrime selbergTrialF d| ≤ 1 :=
  abs_selbergOptRho_le_one hP hy (isMultiplicativeOnDivisors_selbergTrialF P)
    (isMultiplicativeOnDivisors_selbergTrialFPrime P)
    (fun _ hp ↦ ⟨one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp),
      selbergTrialFPrime_prime_eq_sub_one (Nat.prime_of_mem_primeFactors hp)⟩) d

/-- Exact quadratic-form evaluation for `selbergOptRho` with trial functions `selbergTrialF` and
`selbergTrialFPrime`. -/
theorem sum_mul_sq_selbergOptRho_selbergTrialF_eq_inv {P : ℕ} (hP : Squarefree P) {y : ℝ}
    (hy : 1 ≤ y) :
    ∑ d ∈ P.divisors, selbergTrialFPrime d *
        (∑ m ∈ P.divisors with d ∣ m,
          selbergOptRho P y selbergTrialFPrime selbergTrialF m / selbergTrialF m) ^ 2 =
      (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / selbergTrialFPrime δ)⁻¹ :=
  sum_mul_sq_selbergOptRho_eq_inv hP hy (isMultiplicativeOnDivisors_selbergTrialF P)
    (isMultiplicativeOnDivisors_selbergTrialFPrime P)
    (fun _ hp ↦ ⟨one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp),
      selbergTrialFPrime_prime_eq_sub_one (Nat.prime_of_mem_primeFactors hp)⟩)

end Papers.arxiv_2607_05707

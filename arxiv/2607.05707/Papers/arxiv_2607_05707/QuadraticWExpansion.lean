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

/-!
# Quadratic Sieve Sum Expansion and Bounds for `arXiv:2607.05707`

Formalization of the corrected appendix expansion of the quadratic sieve sum $W$ in John B.
Friedlander's *A weaker but simpler sieve inequality* (`arXiv:2607.05707`, Section 4, lines
329–393), using standard Lean axioms: local Euler products (`sieveV`, `sieveV0`, `moebiusTotient`),
Möbius inversion and $\Phi(b)$ (`appendixPhi`, `moebius_inversion_divisorTheta`,
`sum_divisors_dvd_div_eq_sum_appendixPhi`, `appendixPhi_eq`), the quadratic expansion `(3.2)`
(`appendixPhiPair`, `sieveQuadraticW_eq_sieveV_sq_mul_sum_appendixPhiPair`,
`appendixPhiPair_eq_prod`), the comparison $V \le V_0 V^2 \le e V$, and the bound `(3.3)` via
`appendixPsi`.
-/

public section

namespace Papers.arxiv_2607_05707

/-! ### Local Euler Products $V(P)$, $V_0(P)$ and Möbius-Totient Weight -/

/-- Local Euler product $V(P) = \prod_{p \mid P} (1 - 1/p)$. -/
noncomputable def sieveV (P : ℕ) : ℝ := ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))

/-- Definitional formula for `sieveV`. -/
theorem sieveV_def (P : ℕ) : sieveV P = ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) := by rfl

/-- Evaluation of `sieveV` at $0$. -/
@[simp] theorem sieveV_zero : sieveV 0 = 1 := by simp [sieveV_def]

/-- Evaluation of `sieveV` at $1$. -/
@[simp] theorem sieveV_one : sieveV 1 = 1 := by simp [sieveV_def]

/-- Relation $V(P) = \varphi(P) / P$ for $P \ne 0$. -/
theorem sieveV_eq_totient_div {P : ℕ} (hP : P ≠ 0) :
    sieveV P = (P.totient : ℝ) / (P : ℝ) := by
  have hQ : (P.totient : ℚ) = (P : ℚ) * ∏ p ∈ P.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors P
  have hR : (P.totient : ℝ) = (P : ℝ) * ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) := by
    simpa [one_div] using congrArg (fun x : ℚ ↦ (x : ℝ)) hQ
  rw [sieveV_def, hR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hP)]

/-- Strict positivity of `sieveV P` for $P \ne 0$. -/
theorem sieveV_pos {P : ℕ} (hP : P ≠ 0) : 0 < sieveV P := by
  rw [sieveV_eq_totient_div hP]
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hP)))
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP))

/-- Nonnegativity of `sieveV P` for all $P$. -/
theorem sieveV_nonneg (P : ℕ) : 0 ≤ sieveV P := by
  rcases eq_or_ne P 0 with rfl | hP <;> [simp; exact (sieveV_pos hP).le]

/-- Coprime multiplicativity of `sieveV`. -/
theorem sieveV_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    sieveV (a * b) = sieveV a * sieveV b := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain rfl : b = 1 := (Nat.coprime_zero_left b).mp hab; simp
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 1 := (Nat.coprime_zero_right a).mp hab; simp
  rw [sieveV_def, sieveV_def, sieveV_def, hab.primeFactors_mul,
    Finset.prod_union hab.disjoint_primeFactors]

/-- Auxiliary Euler product $V_0(P) = \prod_{p \mid P} \bigl(1 + p / (p - 1)^2\bigr)$. -/
noncomputable def sieveV0 (P : ℕ) : ℝ :=
  ∏ p ∈ P.primeFactors, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2)

/-- Definitional formula for `sieveV0`. -/
theorem sieveV0_def (P : ℕ) :
    sieveV0 P = ∏ p ∈ P.primeFactors, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by rfl

/-- Evaluation of `sieveV0` at $0$. -/
@[simp] theorem sieveV0_zero : sieveV0 0 = 1 := by simp [sieveV0_def]

/-- Evaluation of `sieveV0` at $1$. -/
@[simp] theorem sieveV0_one : sieveV0 1 = 1 := by simp [sieveV0_def]

/-- Strict positivity of `sieveV0 P`. -/
theorem sieveV0_pos (P : ℕ) : 0 < sieveV0 P := by
  rw [sieveV0_def]; refine Finset.prod_pos fun p hp ↦ ?_
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  positivity

/-- Möbius-totient product $f(c) = \mu(c)\varphi(c)$. -/
noncomputable def moebiusTotient (c : ℕ) : ℝ :=
  (ArithmeticFunction.moebius c : ℝ) * (c.totient : ℝ)

/-- Definitional formula for `moebiusTotient`. -/
theorem moebiusTotient_def (c : ℕ) :
    moebiusTotient c = (ArithmeticFunction.moebius c : ℝ) * (c.totient : ℝ) := by rfl

/-- Evaluation of `moebiusTotient` at $0$. -/
@[simp] theorem moebiusTotient_zero : moebiusTotient 0 = 0 := by simp [moebiusTotient_def]

/-- Evaluation of `moebiusTotient` at $1$. -/
@[simp] theorem moebiusTotient_one : moebiusTotient 1 = 1 := by simp [moebiusTotient_def]

/-- Evaluation of `moebiusTotient` at a prime $p$. -/
theorem moebiusTotient_prime {p : ℕ} (hp : p.Prime) : moebiusTotient p = -((p : ℝ) - 1) := by
  rw [moebiusTotient_def, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le]; norm_num

/-- Coprime multiplicativity of `moebiusTotient`. -/
theorem moebiusTotient_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    moebiusTotient (a * b) = moebiusTotient a * moebiusTotient b := by
  simp only [moebiusTotient_def,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    Nat.totient_mul hab, Int.cast_mul, Nat.cast_mul]; ring

private theorem sum_divisors_eq_prod_one_add_of_squarefree {P : ℕ} (hP : Squarefree P)
    {g : ℕ → ℝ} (hg : Nat.IsMultiplicativeOnDivisors P g) :
    ∑ d ∈ P.divisors, g d = ∏ p ∈ P.primeFactors, (1 + g p) := by
  revert hg
  refine Nat.squarefree_induction (P := fun Q ↦ Nat.IsMultiplicativeOnDivisors Q g →
      ∑ d ∈ Q.divisors, g d = ∏ p ∈ Q.primeFactors, (1 + g p))
    (fun hg ↦ by simp [hg.1]) ?_ hP
  intro p m hp hpm hm ih hg
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have hdiv : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, ?_⟩
    · by_cases hpd : p ∣ d
      · rcases hpd with ⟨d', rfl⟩
        exact Or.inr ⟨d', ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hm.ne_zero⟩, rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm.ne_zero⟩
    · rintro (⟨hd, _⟩ | ⟨d', ⟨hd', _⟩, rfl⟩)
      · exact ⟨hd.trans (dvd_mul_left m p), mul_ne_zero hp.ne_zero hm.ne_zero⟩
      · exact ⟨mul_dvd_mul_left p hd', mul_ne_zero hp.ne_zero hm.ne_zero⟩
  have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨d', _, rfl⟩
      exact hpm ((dvd_mul_right p d').trans (Nat.dvd_of_mem_divisors hx))
  rw [hdiv, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h), hcop.primeFactors_mul,
    hp.primeFactors, Finset.singleton_union,
    Finset.prod_insert (fun h ↦ hpm (Nat.dvd_of_mem_primeFactors h)),
    show ∑ d ∈ m.divisors, g (p * d) = g p * ∑ d ∈ m.divisors, g d by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm := Nat.dvd_of_mem_divisors hd
      exact hg.2 (dvd_mul_right p m) (hdm.trans (dvd_mul_left m p)) (hcop.coprime_dvd_right hdm),
    ih (hg.mono_dvd (dvd_mul_left m p))]; ring

private theorem sum_divisors_moebius_div_eq_sieveV {Q : ℕ} (hQ : Squarefree Q) :
    ∑ a ∈ Q.divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) = sieveV Q := by
  let g : ℕ → ℝ := fun a ↦ (ArithmeticFunction.moebius a : ℝ) / (a : ℝ)
  have hg : Nat.IsMultiplicativeOnDivisors Q g := ⟨by simp [g], fun _ _ _ _ hab ↦ by
    simp only [g, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
      Int.cast_mul, Nat.cast_mul]; ring⟩
  rw [show ∑ a ∈ Q.divisors, (ArithmeticFunction.moebius a : ℝ) / (a : ℝ) =
      ∑ a ∈ Q.divisors, g a from rfl, sum_divisors_eq_prod_one_add_of_squarefree hQ hg, sieveV_def]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [g, ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp),
    Int.cast_neg, Int.cast_one]; ring

private theorem gcd_mul_of_coprime {b d₁ d₂ : ℕ} (hd : d₁.Coprime d₂) :
    b.gcd (d₁ * d₂) = b.gcd d₁ * b.gcd d₂ := by
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hd).mpr (Nat.gcd_dvd_right b (d₁ * d₂))
  rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right d₁ d₂),
    Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left d₂ d₁)] at h; exact h.symm

private theorem prime_poly_pos {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) ^ 2 - (p : ℝ) + 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

private theorem prod_prime_poly_inv_nonneg (n : ℕ) :
    0 ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹ :=
  Finset.prod_nonneg fun _ hp ↦
    inv_nonneg.mpr (prime_poly_pos (Nat.prime_of_mem_primeFactors hp)).le

/-! ### Appendix Coupling Coefficients $\Phi(b)$, $\Phi(b_1, b_2)$, and $\Psi(b_1)$ -/

/-- Single-variable coupling coefficient $\Phi(b)$ in the Möbius expansion of the inner sum. -/
noncomputable def appendixPhi (P d b : ℕ) : ℝ :=
  ∑ a ∈ P.divisors with a.Coprime b ∧ (d / (b.gcd d)) ∣ a,
    (ArithmeticFunction.moebius a : ℝ) / ((a : ℝ) * (b : ℝ))

/-- Definitional formula for `appendixPhi`. -/
theorem appendixPhi_def (P d b : ℕ) :
    appendixPhi P d b = ∑ a ∈ P.divisors with a.Coprime b ∧ (d / (b.gcd d)) ∣ a,
      (ArithmeticFunction.moebius a : ℝ) / ((a : ℝ) * (b : ℝ)) := by rfl

/-- Evaluation of `appendixPhi` at $P = 0$. -/
@[simp] theorem appendixPhi_zero_left (d b : ℕ) : appendixPhi 0 d b = 0 := by
  simp [appendixPhi_def]

/-- Evaluation of `appendixPhi` at $b = 0$. -/
@[simp] theorem appendixPhi_zero_right (P d : ℕ) : appendixPhi P d 0 = 0 := by
  simp [appendixPhi_def]

/-- Bilinear coupling coefficient $\Phi(b_1, b_2)$ in the quadratic expansion of $W$. -/
noncomputable def appendixPhiPair (P b₁ b₂ : ℕ) : ℝ :=
  ((b₁.totient : ℝ) * (b₂.totient : ℝ))⁻¹ *
    ∑ d ∈ P.divisors,
      moebiusTotient (b₁.gcd d) * moebiusTotient (b₂.gcd d) * (d : ℝ) * (d.totient : ℝ)⁻¹ ^ 2

/-- Definitional formula for `appendixPhiPair`. -/
theorem appendixPhiPair_def (P b₁ b₂ : ℕ) :
    appendixPhiPair P b₁ b₂ = ((b₁.totient : ℝ) * (b₂.totient : ℝ))⁻¹ *
      ∑ d ∈ P.divisors, moebiusTotient (b₁.gcd d) * moebiusTotient (b₂.gcd d) * (d : ℝ) *
        (d.totient : ℝ)⁻¹ ^ 2 := by rfl

/-- Evaluation of `appendixPhiPair` at $P = 0$. -/
@[simp] theorem appendixPhiPair_zero_left (b₁ b₂ : ℕ) : appendixPhiPair 0 b₁ b₂ = 0 := by
  simp [appendixPhiPair_def]

/-- Evaluation of `appendixPhiPair` at $b_1 = 0$. -/
@[simp] theorem appendixPhiPair_zero_mid (P b₂ : ℕ) : appendixPhiPair P 0 b₂ = 0 := by
  simp [appendixPhiPair_def]

/-- Evaluation of `appendixPhiPair` at $b_2 = 0$. -/
@[simp] theorem appendixPhiPair_zero_right (P b₁ : ℕ) : appendixPhiPair P b₁ 0 = 0 := by
  simp [appendixPhiPair_def]

/-- Auxiliary divisor sum $\Psi(b_1)$ arising from bounding the inner sum over $b_2$. -/
noncomputable def appendixPsi (P b₁ : ℕ) : ℝ :=
  ∑ b ∈ P.divisors,
    (tauK 2 b : ℝ) * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
      (∏ p ∈ (b₁.gcd b).primeFactors, ((p : ℝ) ^ 3 + 1))

/-- Definitional formula for `appendixPsi`. -/
theorem appendixPsi_def (P b₁ : ℕ) :
    appendixPsi P b₁ = ∑ b ∈ P.divisors,
      (tauK 2 b : ℝ) * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
        (∏ p ∈ (b₁.gcd b).primeFactors, ((p : ℝ) ^ 3 + 1)) := by rfl

/-- Evaluation of `appendixPsi` at $P = 0$. -/
@[simp] theorem appendixPsi_zero_left (b₁ : ℕ) : appendixPsi 0 b₁ = 0 := by simp [appendixPsi_def]

/-- Evaluation of `appendixPsi` at $P = 1$. -/
@[simp] theorem appendixPsi_one_left (b₁ : ℕ) : appendixPsi 1 b₁ = 1 := by simp [appendixPsi_def]

private theorem appendixPsi_nonneg (P b₁ : ℕ) : 0 ≤ appendixPsi P b₁ := by
  rw [appendixPsi_def]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (prod_prime_poly_inv_nonneg c))
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-! ### Möbius Inversion and Evaluation of $\Phi(b)$ -/

/-- Möbius inversion recovering $\lambda_m$ from `divisorTheta lam`:
$\lambda_m = \sum_{a \mid m} \mu(a)\,\theta_{m/a}$ for $m \ge 1$. -/
theorem moebius_inversion_divisorTheta (lam : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    lam m = ∑ a ∈ m.divisors, (ArithmeticFunction.moebius a : ℝ) * divisorTheta lam (m / a) := by
  have hinv : ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℝ) * divisorTheta lam x.2 = lam n :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp fun n _ ↦ (divisorTheta_def lam n).symm
  rw [← hinv m hm, Nat.sum_divisorsAntidiagonal
    (f := fun a b ↦ (ArithmeticFunction.moebius a : ℝ) * divisorTheta lam b)]

private theorem dvd_mul_iff_div_gcd_dvd {a b d : ℕ} (hd : d ≠ 0) :
    d ∣ a * b ↔ d / b.gcd d ∣ a := by
  have hg_pos : 0 < b.gcd d := Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hd)
  have hcop : (b / b.gcd d).Coprime (d / b.gcd d) := Nat.coprime_div_gcd_div_gcd hg_pos
  conv_lhs => lhs; rw [← Nat.mul_div_cancel' (b.gcd_dvd_right d)]
  conv_lhs => rhs; rhs; rw [← Nat.mul_div_cancel' (b.gcd_dvd_left d)]
  rw [mul_left_comm a, Nat.mul_dvd_mul_iff_left hg_pos, hcop.symm.dvd_mul_right]

/-- Re-indexing of the inner divisor sum $\sum_{m \mid P,\, d \mid m} \lambda_m / m$ in terms
of `divisorTheta lam b` and `appendixPhi P d b`. -/
theorem sum_divisors_dvd_div_eq_sum_appendixPhi {P d : ℕ} (hP : Squarefree P) (hd : d ∣ P)
    (lam : ℕ → ℝ) :
    (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) =
      ∑ b ∈ P.divisors, divisorTheta lam b * appendixPhi P d b := by
  have hP0 := hP.ne_zero
  have hd0 : d ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hd))
  let T := (P.divisors ×ˢ P.divisors).filter
    (fun x : ℕ × ℕ ↦ x.1.Coprime x.2 ∧ (d / (x.2.gcd d)) ∣ x.1)
  let f : ℕ × ℕ → ℝ := fun x ↦
    (ArithmeticFunction.moebius x.1 : ℝ) * divisorTheta lam x.2 / ((x.1 : ℝ) * (x.2 : ℝ))
  have hfib : (∑ x ∈ T, f x) =
      ∑ m ∈ P.divisors with d ∣ m, ∑ x ∈ T with x.1 * x.2 = m, f x := by
    refine (Finset.sum_fiberwise_of_maps_to (s := T) (t := P.divisors.filter (d ∣ ·))
      (g := fun x : ℕ × ℕ ↦ x.1 * x.2) ?_ f).symm
    intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxP, hcop, hda⟩
    rcases Finset.mem_product.mp hxP with ⟨hx1, hx2⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_divisors hx1) (Nat.dvd_of_mem_divisors hx2), hP0⟩,
      (dvd_mul_iff_div_gcd_dvd hd0).mpr hda⟩
  have hinner_m : ∀ m ∈ P.divisors.filter (d ∣ ·),
      (∑ x ∈ T with x.1 * x.2 = m, f x) = lam m / (m : ℝ) := by
    intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmP, hdm⟩
    have hm_dvd := Nat.dvd_of_mem_divisors hmP; have hm_pos := Nat.pos_of_mem_divisors hmP
    have hset : (T.filter fun x ↦ x.1 * x.2 = m) = m.divisorsAntidiagonal := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
        Nat.mem_divisorsAntidiagonal, T]
      exact ⟨fun ⟨_, hab⟩ ↦ ⟨hab, hm_pos.ne'⟩, fun ⟨hab, _⟩ ↦
        ⟨⟨⟨⟨(hab ▸ dvd_mul_right a b).trans hm_dvd, hP0⟩,
          ⟨(hab ▸ dvd_mul_left b a).trans hm_dvd, hP0⟩⟩,
          (Nat.squarefree_mul_iff.mp (hab ▸ hP.squarefree_of_dvd hm_dvd)).1,
          (dvd_mul_iff_div_gcd_dvd hd0).mp (hab ▸ hdm)⟩, hab⟩⟩
    rw [hset, Finset.sum_congr rfl (fun x hx ↦ show f x =
        ((ArithmeticFunction.moebius x.1 : ℝ) * divisorTheta lam x.2) * (m : ℝ)⁻¹ by
      simp only [f, div_eq_mul_inv]; rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul]),
      ← Finset.sum_mul, Nat.sum_divisorsAntidiagonal
        (f := fun a b ↦ (ArithmeticFunction.moebius a : ℝ) * divisorTheta lam b),
      ← moebius_inversion_divisorTheta lam hm_pos, div_eq_mul_inv]
  have hinner_b : (∑ x ∈ T, f x) = ∑ b ∈ P.divisors, divisorTheta lam b * appendixPhi P d b := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [appendixPhi_def, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : a.Coprime b ∧ (d / (b.gcd d)) ∣ a <;> simp [f, h]; ring
  rw [← hinner_b, hfib, Finset.sum_congr rfl hinner_m]

/-- Explicit Euler-product formula for `appendixPhi P d b`. -/
theorem appendixPhi_eq {P d b : ℕ} (hP : Squarefree P) (hd : d ∣ P) (hb : b ∣ P) :
    appendixPhi P d b =
      ((ArithmeticFunction.moebius d : ℝ) * moebiusTotient (b.gcd d) /
        ((d.totient : ℝ) * (b.totient : ℝ))) * sieveV P := by
  have hP0 := hP.ne_zero
  have hd0 : d ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hd))
  have hb0 : b ≠ 0 := fun h ↦ hP0 (zero_dvd_iff.mp (h ▸ hb))
  set g := b.gcd d; set d₀ := d / g
  have hd_eq : d = g * d₀ := (Nat.mul_div_cancel' (b.gcd_dvd_right d)).symm
  have hd_sq := hP.squarefree_of_dvd hd
  have hgd0_cop : g.Coprime d₀ := (Nat.squarefree_mul_iff.mp (hd_eq ▸ hd_sq)).1
  have hd₀_dvd_d : d₀ ∣ d := ⟨g, by rw [hd_eq, mul_comm]⟩
  have hd₀0 : d₀ ≠ 0 := fun h ↦ hd0 (by simp [hd_eq, h])
  have hg0 : g ≠ 0 := fun h ↦ hd0 (by simp [hd_eq, h])
  have hd₀b_cop : d₀.Coprime b := Nat.coprime_of_dvd fun p hp hpd₀ hpb ↦
    hp.not_dvd_one (hgd0_cop.symm ▸ Nat.dvd_gcd hpd₀ (Nat.dvd_gcd hpb (hpd₀.trans hd₀_dvd_d)))
  rcases hd₀b_cop.mul_dvd_of_dvd_of_dvd (hd₀_dvd_d.trans hd) hb with ⟨Q, hPQ⟩
  have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by simp [hPQ, h])
  have hPQ_sq := Nat.squarefree_mul_iff.mp (hPQ ▸ hP)
  have hset : (P.divisors.filter fun a ↦ a.Coprime b ∧ d₀ ∣ a) = Q.divisors.image (d₀ * ·) := by
    ext a; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨haP, _⟩, hab, ⟨a', rfl⟩⟩
      have hd₀a'_cop : d₀.Coprime a' := (Nat.squarefree_mul_iff.mp (hP.squarefree_of_dvd haP)).1
      exact ⟨a', ⟨(hd₀a'_cop.symm.mul_right (Nat.coprime_mul_iff_left.mp hab).2).dvd_of_dvd_mul_left
        (hPQ ▸ (dvd_mul_left a' d₀).trans haP), hQ0⟩, rfl⟩
    · rintro ⟨a', ⟨⟨u, rfl⟩, _⟩, rfl⟩
      exact ⟨⟨⟨b * u, by rw [hPQ]; ring⟩, hP0⟩, hd₀b_cop.mul_left
        ((Nat.coprime_mul_iff_left.mp hPQ_sq.1).2.symm.coprime_dvd_left ⟨u, rfl⟩),
        dvd_mul_right d₀ _⟩
  have hphi_Q : appendixPhi P d b =
      ((ArithmeticFunction.moebius d₀ : ℝ) / ((d₀ : ℝ) * (b : ℝ))) * sieveV Q := by
    rw [appendixPhi_def, hset, Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hd₀0 h),
      ← sum_divisors_moebius_div_eq_sieveV hPQ_sq.2.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' ha' ↦ ?_
    have hcop := (Nat.coprime_mul_iff_left.mp hPQ_sq.1).1.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ha')
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Int.cast_mul, Nat.cast_mul]; ring
  have htot_nz : ∀ {n : ℕ}, n ≠ 0 → (n.totient : ℝ) ≠ 0 := fun hn ↦
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  have hmug_sq : (ArithmeticFunction.moebius g : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (hd_sq.squarefree_of_dvd (b.gcd_dvd_right d))
  rw [hphi_Q, hPQ, sieveV_mul_of_coprime hPQ_sq.1, sieveV_mul_of_coprime hd₀b_cop,
    sieveV_eq_totient_div hd₀0, sieveV_eq_totient_div hb0, moebiusTotient_def, hd_eq,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hgd0_cop, Int.cast_mul,
    Nat.totient_mul hgd0_cop, Nat.cast_mul]
  field_simp [htot_nz hd₀0, htot_nz hb0, htot_nz hg0,
    Nat.cast_ne_zero.mpr hd₀0, Nat.cast_ne_zero.mpr hb0]
  rw [hmug_sq]; ring

/-! ### Quadratic Expansion `(3.2)` and Euler Product for $\Phi(b_1, b_2)$ -/

/-- Expansion of `sieveQuadraticW` in terms of `divisorTheta` and `appendixPhiPair`. -/
theorem sieveQuadraticW_eq_sieveV_sq_mul_sum_appendixPhiPair {P : ℕ} (hP : Squarefree P)
    (lam : ℕ → ℝ) :
    sieveQuadraticW P lam =
      sieveV P ^ 2 *
        ∑ b₁ ∈ P.divisors, ∑ b₂ ∈ P.divisors,
          divisorTheta lam b₁ * divisorTheta lam b₂ * appendixPhiPair P b₁ b₂ := by
  rw [sieveQuadraticW_def]
  have hstep1 : ∀ d ∈ P.divisors,
      (d : ℝ) * (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) ^ 2 =
        sieveV P ^ 2 * ∑ b₁ ∈ P.divisors, ∑ b₂ ∈ P.divisors,
          divisorTheta lam b₁ * divisorTheta lam b₂ * ((b₁.totient : ℝ) * (b₂.totient : ℝ))⁻¹ *
            (moebiusTotient (b₁.gcd d) * moebiusTotient (b₂.gcd d) * (d : ℝ) *
              (d.totient : ℝ)⁻¹ ^ 2) := by
    intro d hd; have hdP := Nat.dvd_of_mem_divisors hd
    have hmud_sq : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (hP.squarefree_of_dvd hdP)
    have hsum_b :
        (∑ b ∈ P.divisors, divisorTheta lam b * appendixPhi P d b) =
          (sieveV P * (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ)) *
            ∑ b ∈ P.divisors,
              divisorTheta lam b * moebiusTotient (b.gcd d) / (b.totient : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [appendixPhi_eq hP hdP (Nat.dvd_of_mem_divisors hb)]; ring
    rw [sum_divisors_dvd_div_eq_sum_appendixPhi hP hdP lam, hsum_b, mul_pow, div_pow, mul_pow,
      pow_two (∑ b ∈ P.divisors, divisorTheta lam b * moebiusTotient (b.gcd d) / (b.totient : ℝ)),
      Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    rw [hmud_sq]; ring
  rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [appendixPhiPair_def]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem filter_dvd_primeFactors {P b : ℕ} (hP : Squarefree P) (hb : b ∣ P) :
    P.primeFactors.filter (· ∣ b) = b.primeFactors := by
  have hb0 : b ≠ 0 := fun h ↦ hP.ne_zero (zero_dvd_iff.mp (h ▸ hb))
  ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨hp, _, _⟩, hpb⟩ ↦ ⟨hp, hpb, hb0⟩,
    fun ⟨hp, hpb, _⟩ ↦ ⟨⟨hp, hpb.trans hb, hP.ne_zero⟩, hpb⟩⟩

private theorem prod_filter_dvd_eq_prod_primeFactors {P b : ℕ} (hP : Squarefree P) (hb : b ∣ P)
    (f : ℕ → ℝ) :
    (∏ p ∈ P.primeFactors, if p ∣ b then f p else 1) = ∏ p ∈ b.primeFactors, f p := by
  rw [← Finset.prod_filter, filter_dvd_primeFactors hP hb]

private theorem totient_eq_prod_primeFactors_sub_one {b : ℕ} (hb : Squarefree b) :
    (b.totient : ℝ) = ∏ p ∈ b.primeFactors, ((p : ℝ) - 1) := by
  have h : (b.totient : ℝ) = (b : ℝ) * sieveV b := by
    rw [sieveV_eq_totient_div hb.ne_zero, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne_zero)]
  rw [h, sieveV_def]
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hb]
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  field_simp [Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]

private theorem moebius_eq_prod_primeFactors_neg_one {b : ℕ} (hb : Squarefree b) :
    (ArithmeticFunction.moebius b : ℝ) = ∏ _p ∈ b.primeFactors, (-1 : ℝ) := by
  refine Nat.squarefree_induction (P := fun n ↦
    (ArithmeticFunction.moebius n : ℝ) = ∏ _p ∈ n.primeFactors, (-1 : ℝ)) (by simp) ?_ hb
  intro p m hp hpm _ ih; have hcop := hp.coprime_iff_not_dvd.mpr hpm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul,
    ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one,
    hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union,
    Finset.prod_insert (fun h ↦ hpm (Nat.dvd_of_mem_primeFactors h)), ih]

/-- Euler product formula for `appendixPhiPair P b₁ b₂` on squarefree $P$. -/
theorem appendixPhiPair_eq_prod {P b₁ b₂ : ℕ} (hP : Squarefree P) (hb₁ : b₁ ∣ P) (hb₂ : b₂ ∣ P) :
    appendixPhiPair P b₁ b₂ =
      (ArithmeticFunction.moebius b₁ : ℝ) * (ArithmeticFunction.moebius b₂ : ℝ) *
        (∏ p ∈ b₁.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
        (∏ p ∈ b₂.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
        (∏ p ∈ (b₁.gcd b₂).primeFactors, ((p : ℝ) ^ 3 + 1)) * sieveV0 P := by
  let F : ℕ → ℝ := fun d ↦
    moebiusTotient (b₁.gcd d) * moebiusTotient (b₂.gcd d) * (d : ℝ) * (d.totient : ℝ)⁻¹ ^ 2
  have hF : Nat.IsMultiplicativeOnDivisors P F := ⟨by simp [F], fun d₁ d₂ _ _ hcop ↦ by
    have hcg₁ := (hcop.coprime_dvd_left (Nat.gcd_dvd_right b₁ d₁)).coprime_dvd_right
      (Nat.gcd_dvd_right b₁ d₂)
    have hcg₂ := (hcop.coprime_dvd_left (Nat.gcd_dvd_right b₂ d₁)).coprime_dvd_right
      (Nat.gcd_dvd_right b₂ d₂)
    simp only [F, gcd_mul_of_coprime hcop, moebiusTotient_mul_of_coprime hcg₁,
      moebiusTotient_mul_of_coprime hcg₂, Nat.totient_mul hcop, Nat.cast_mul]; ring⟩
  have hb₁_sq := hP.squarefree_of_dvd hb₁; have hb₂_sq := hP.squarefree_of_dvd hb₂
  have hgcd_dvd : b₁.gcd b₂ ∣ P := (Nat.gcd_dvd_left b₁ b₂).trans hb₁
  have hgcd_pf : (b₁.gcd b₂).primeFactors = P.primeFactors.filter (fun p ↦ p ∣ b₁ ∧ p ∣ b₂) := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨hp, hpb, _⟩ ↦ ⟨⟨hp, (Nat.dvd_gcd hpb.1 hpb.2).trans hgcd_dvd, hP.ne_zero⟩, hpb⟩,
      fun ⟨⟨hp, _, _⟩, hpb⟩ ↦ ⟨hp, hpb, (hP.squarefree_of_dvd hgcd_dvd).ne_zero⟩⟩
  rw [appendixPhiPair_def,
    show (∑ d ∈ P.divisors, moebiusTotient (b₁.gcd d) * moebiusTotient (b₂.gcd d) *
        (d : ℝ) * (d.totient : ℝ)⁻¹ ^ 2) = ∑ d ∈ P.divisors, F d from rfl,
    sum_divisors_eq_prod_one_add_of_squarefree hP hF,
    totient_eq_prod_primeFactors_sub_one hb₁_sq, totient_eq_prod_primeFactors_sub_one hb₂_sq,
    moebius_eq_prod_primeFactors_neg_one hb₁_sq, moebius_eq_prod_primeFactors_neg_one hb₂_sq,
    ← prod_filter_dvd_eq_prod_primeFactors hP hb₁ (fun p ↦ (p : ℝ) - 1),
    ← prod_filter_dvd_eq_prod_primeFactors hP hb₂ (fun p ↦ (p : ℝ) - 1),
    ← prod_filter_dvd_eq_prod_primeFactors hP hb₁ (fun _ ↦ (-1 : ℝ)),
    ← prod_filter_dvd_eq_prod_primeFactors hP hb₂ (fun _ ↦ (-1 : ℝ)),
    ← prod_filter_dvd_eq_prod_primeFactors hP hb₁ (fun p ↦ ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹),
    ← prod_filter_dvd_eq_prod_primeFactors hP hb₂ (fun p ↦ ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹),
    hgcd_pf, Finset.prod_filter, sieveV0_def, mul_inv,
    ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hV0_fac : 1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 =
      ((p : ℝ) ^ 2 - (p : ℝ) + 1) * ((p : ℝ) - 1)⁻¹ ^ 2 := by field_simp [hpm1]; ring
  have hm_inv : ((p : ℝ) - 1)⁻¹ * ((p : ℝ) - 1) = 1 := inv_mul_cancel₀ hpm1
  have hq_inv : ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹ * ((p : ℝ) ^ 2 - (p : ℝ) + 1) = 1 :=
    inv_mul_cancel₀ (prime_poly_pos hpp).ne'
  have hgcd_eval : ∀ {b : ℕ},
      moebiusTotient (b.gcd p) = if p ∣ b then -((p : ℝ) - 1) else 1 := fun {b} ↦ by
    by_cases hpb : p ∣ b
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpb h), Nat.gcd_eq_right hpb,
        moebiusTotient_prime hpp]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpb),
        (hpp.coprime_iff_not_dvd.mpr hpb).symm.gcd_eq_one, moebiusTotient_one]
  simp only [F, Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
  rw [hgcd_eval, hgcd_eval]
  have hsingle : ((p : ℝ) - 1)⁻¹ * (1 + -((p : ℝ) - 1) * (p : ℝ) * ((p : ℝ) - 1)⁻¹ ^ 2) =
      (-1) * ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹ * (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [hV0_fac]
    linear_combination ((p : ℝ) - 1)⁻¹ ^ 2 * hq_inv - ((p : ℝ) - 1)⁻¹ * hm_inv -
      (p : ℝ) * ((p : ℝ) - 1)⁻¹ ^ 2 * hm_inv
  by_cases h1 : p ∣ b₁ <;> by_cases h2 : p ∣ b₂ <;> simp only [h1, h2, and_self, and_true,
    and_false, ↓reduceIte, inv_one, one_mul, mul_one]
  · rw [hV0_fac, show (p : ℝ) ^ 3 + 1 = ((p : ℝ) + 1) * ((p : ℝ) ^ 2 - (p : ℝ) + 1) by ring]
    calc ((p : ℝ) - 1)⁻¹ * ((p : ℝ) - 1)⁻¹ *
          (1 + -((p : ℝ) - 1) * -((p : ℝ) - 1) * (p : ℝ) * ((p : ℝ) - 1)⁻¹ ^ 2)
        = (1 + (p : ℝ) * (((p : ℝ) - 1)⁻¹ * ((p : ℝ) - 1)) ^ 2) * ((p : ℝ) - 1)⁻¹ ^ 2 := by ring
      _ = (((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹ * ((p : ℝ) ^ 2 - (p : ℝ) + 1)) *
            (((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹ * ((p : ℝ) ^ 2 - (p : ℝ) + 1)) *
            ((p : ℝ) + 1) * ((p : ℝ) - 1)⁻¹ ^ 2 := by rw [hm_inv, hq_inv]; ring
      _ = _ := by ring
  · exact hsingle
  · exact hsingle
  · rw [div_eq_mul_inv, inv_pow]

/-! ### Comparison $V \le V_0 V^2 \le e V$ -/

private theorem sum_Ico_inv_mul_pred_eq (N : ℕ) :
    ∑ n ∈ Finset.Ico 2 N, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      if N ≤ 2 then 0 else 1 - 1 / ((N : ℝ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases lt_trichotomy N 2 with hlt | rfl | hgt
    · have hle : N + 1 ≤ 2 := by omega
      rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty,
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    · rw [show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton]; norm_num
    · have hnot : ¬ N + 1 ≤ 2 := by omega
      have hnot' : ¬ N ≤ 2 := by omega
      rw [Finset.sum_Ico_succ_top hgt.le, ih, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right]
      have : (2 : ℝ) < N := by exact_mod_cast hgt
      field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]; ring

private theorem sum_inv_mul_pred_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  let N := S.sup id + 1
  have hsub : S ⊆ Finset.Ico 2 N := fun p hp ↦
    Finset.mem_Ico.mpr ⟨hS p hp, Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  have hnn : ∀ n ∈ Finset.Ico 2 N, n ∉ S → 0 ≤ (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    fun n hn _ ↦ by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
  rw [sum_Ico_inv_mul_pred_eq N]; split_ifs with hN
  · norm_num
  · have : (2 : ℝ) < N := by exact_mod_cast lt_of_not_ge hN
    have : 0 < 1 / ((N : ℝ) - 1) := div_pos zero_lt_one (by linarith)
    linarith

private theorem prod_one_add_div_mul_pred_le_exp {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p)
    {c : ℝ} (hc : 0 ≤ c) :
    (∏ p ∈ S, (1 + c / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ Real.exp c := by
  calc (∏ p ∈ S, (1 + c / ((p : ℝ) * ((p : ℝ) - 1))))
      ≤ ∏ p ∈ S, Real.exp (c / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.prod_le_prod₀ (fun p hp ↦ by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
          exact add_nonneg zero_le_one (div_nonneg hc (by nlinarith)))
          fun _ _ ↦ (add_comm 1 _).le.trans (Real.add_one_le_exp _)
    _ = Real.exp (c * ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← Real.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp c := Real.exp_le_exp.mpr (by have := sum_inv_mul_pred_le_one S hS; nlinarith)

/-- Product identity $V_0(P) V(P)^2 = \prod_{p \mid P} (1 - 1/p + 1/p^2)$. -/
theorem sieveV0_mul_sieveV_sq_eq (P : ℕ) :
    sieveV0 P * sieveV P ^ 2 = ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  rw [sieveV0_def, sieveV_def, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring

/-- Lower comparison $V(P) \le V_0(P) V(P)^2$. -/
theorem sieveV_le_sieveV0_mul_sieveV_sq (P : ℕ) : sieveV P ≤ sieveV0 P * sieveV P ^ 2 := by
  nth_rw 1 [sieveV_def]; rw [sieveV0_mul_sieveV_sq_eq]
  refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ le_add_of_nonneg_right (by positivity)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith); linarith

/-- Upper comparison $V_0(P) V(P)^2 \le e V(P)$. -/
theorem sieveV0_mul_sieveV_sq_le_exp_one_mul_sieveV (P : ℕ) :
    sieveV0 P * sieveV P ^ 2 ≤ Real.exp 1 * sieveV P := by
  have hprod : sieveV0 P * sieveV P ^ 2 =
      sieveV P * ∏ p ∈ P.primeFactors, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [sieveV0_mul_sieveV_sq_eq, sieveV_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hprod, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left
    (prod_one_add_div_mul_pred_le_exp (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
      zero_le_one) (sieveV_nonneg P)

/-! ### Bound via $\Psi(b_1)$ and Equation `(3.3)` -/

/-- Upper bound for `sieveQuadraticW` in terms of `appendixPsi`. -/
theorem sieveQuadraticW_le_mul_sum_appendixPsi {P : ℕ} (hP : Squarefree P) {lam : ℕ → ℝ}
    (hlam : ∀ d ∈ P.divisors, |lam d| ≤ 1) :
    sieveQuadraticW P lam ≤
      sieveV0 P * sieveV P ^ 2 *
        ∑ b₁ ∈ P.divisors,
          |divisorTheta lam b₁| * (∏ p ∈ b₁.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
            appendixPsi P b₁ := by
  rw [sieveQuadraticW_eq_sieveV_sq_mul_sum_appendixPhiPair hP lam]
  have hmu : ∀ n : ℕ, |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := fun n ↦ by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one : |ArithmeticFunction.moebius n| ≤ 1)
  have hterm : ∀ b₁ ∈ P.divisors,
      (∑ b₂ ∈ P.divisors, divisorTheta lam b₁ * divisorTheta lam b₂ * appendixPhiPair P b₁ b₂) ≤
        sieveV0 P * |divisorTheta lam b₁| *
          (∏ p ∈ b₁.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) * appendixPsi P b₁ := by
    intro b₁ hb₁; have hb₁P := Nat.dvd_of_mem_divisors hb₁
    let P₁ := ∏ p ∈ b₁.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹
    have hP₁_nn : 0 ≤ P₁ := prod_prime_poly_inv_nonneg b₁
    have hV0_nn : 0 ≤ sieveV0 P := (sieveV0_pos P).le
    have h1_nn : 0 ≤ sieveV0 P * |divisorTheta lam b₁| * P₁ := by positivity
    have hinner : ∀ b₂ ∈ P.divisors,
        divisorTheta lam b₁ * divisorTheta lam b₂ * appendixPhiPair P b₁ b₂ ≤
          sieveV0 P * |divisorTheta lam b₁| * P₁ *
            ((tauK 2 b₂ : ℝ) * (∏ p ∈ b₂.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
              (∏ p ∈ (b₁.gcd b₂).primeFactors, ((p : ℝ) ^ 3 + 1))) := by
      intro b₂ hb₂; have hb₂P := Nat.dvd_of_mem_divisors hb₂
      let P₂ := ∏ p ∈ b₂.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹
      let G₁₂ := ∏ p ∈ (b₁.gcd b₂).primeFactors, ((p : ℝ) ^ 3 + 1)
      have hP₂_nn : 0 ≤ P₂ := prod_prime_poly_inv_nonneg b₂
      have hG_nn : 0 ≤ G₁₂ := Finset.prod_nonneg fun _ _ ↦ by positivity
      have htheta₂ : |divisorTheta lam b₂| ≤ (tauK 2 b₂ : ℝ) := by
        rw [tauK_two_eq_card_divisors]
        exact abs_divisorTheta_le_card_divisors fun d hd ↦
          hlam d (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hb₂P, hP.ne_zero⟩)
      rw [appendixPhiPair_eq_prod hP hb₁P hb₂P]
      calc _ ≤ |divisorTheta lam b₁ * divisorTheta lam b₂ *
              ((ArithmeticFunction.moebius b₁ : ℝ) * (ArithmeticFunction.moebius b₂ : ℝ) *
                P₁ * P₂ * G₁₂ * sieveV0 P)| := le_abs_self _
        _ = sieveV0 P * |divisorTheta lam b₁| * P₁ *
              (|divisorTheta lam b₂| * (|(ArithmeticFunction.moebius b₁ : ℝ)| *
                |(ArithmeticFunction.moebius b₂ : ℝ)|) * P₂ * G₁₂) := by
            simp only [abs_mul, abs_of_nonneg hP₁_nn, abs_of_nonneg hP₂_nn,
              abs_of_nonneg hG_nn, abs_of_nonneg hV0_nn]; ring
        _ ≤ sieveV0 P * |divisorTheta lam b₁| * P₁ *
              ((tauK 2 b₂ : ℝ) * (1 * 1) * P₂ * G₁₂) := by
            have := hmu b₁; have := hmu b₂; gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hinner).trans_eq ?_; rw [← Finset.mul_sum, appendixPsi_def]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (sq_nonneg (sieveV P))).trans_eq ?_
  simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euler product formula for `appendixPsi P b₁`. -/
theorem appendixPsi_eq_prod {P b₁ : ℕ} (hP : Squarefree P) (hb₁ : b₁ ∣ P) :
    appendixPsi P b₁ =
      (∏ p ∈ P.primeFactors, (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) *
        ∏ p ∈ b₁.primeFactors,
          (1 + 2 * (((p : ℝ) ^ 3 + 1) / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) *
            (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))⁻¹ := by
  let G : ℕ → ℝ := fun b ↦
    (tauK 2 b : ℝ) * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
      (∏ p ∈ (b₁.gcd b).primeFactors, ((p : ℝ) ^ 3 + 1))
  have hG : Nat.IsMultiplicativeOnDivisors P G := ⟨by simp [G], fun a b _ _ hcop ↦ by
    have hcg := (hcop.coprime_dvd_left (Nat.gcd_dvd_right b₁ a)).coprime_dvd_right
      (Nat.gcd_dvd_right b₁ b)
    simp only [G, tauK_mul_of_coprime 2 hcop, Nat.cast_mul, hcop.primeFactors_mul,
      Finset.prod_union hcop.disjoint_primeFactors, gcd_mul_of_coprime hcop,
      hcg.primeFactors_mul, Finset.prod_union hcg.disjoint_primeFactors]; ring⟩
  have hfactor : ∀ p ∈ P.primeFactors, (1 + G p) = (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1)) *
      (if p ∣ b₁ then (1 + 2 * (((p : ℝ) ^ 3 + 1) / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) *
        (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))⁻¹ else 1) := by
    intro p hp; have hpp := Nat.prime_of_mem_primeFactors hp
    have hden : 1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1) ≠ 0 := by
      have := prime_poly_pos hpp; positivity
    simp only [G, tauK_prime 2 hpp, Nat.cast_ofNat, hpp.primeFactors, Finset.prod_singleton]
    by_cases hpb₁ : p ∣ b₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpb₁ h), Nat.gcd_eq_right hpb₁, hpp.primeFactors,
        Finset.prod_singleton, mul_left_comm (1 + 2 / _), mul_inv_cancel₀ hden, mul_one,
        div_eq_mul_inv]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpb₁),
        (hpp.coprime_iff_not_dvd.mpr hpb₁).symm.gcd_eq_one,
        Nat.primeFactors_one, Finset.prod_empty, mul_one, mul_one, div_eq_mul_inv]
  rw [appendixPsi_def, sum_divisors_eq_prod_one_add_of_squarefree hP hG,
    Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, ← Finset.prod_filter,
    filter_dvd_primeFactors hP hb₁]

/-- Exponential-constant upper bound for `appendixPsi P b₁`. -/
theorem appendixPsi_le {P b₁ : ℕ} (hP : Squarefree P) (hb₁ : b₁ ∣ P) :
    appendixPsi P b₁ ≤ Real.exp 2 * (tauK 2 b₁ : ℝ) * ∏ p ∈ b₁.primeFactors, ((p : ℝ) + 3 / 2) := by
  rw [appendixPsi_eq_prod hP hb₁]
  have hP_prod : (∏ p ∈ P.primeFactors, (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) ≤ Real.exp 2 := by
    refine (Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)).trans
      (prod_one_add_div_mul_pred_le_exp (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le)
        (by norm_num))
    · have := prime_poly_pos (Nat.prime_of_mem_primeFactors hp); positivity
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 - (p : ℝ) + 1 := by nlinarith
      gcongr
  have hnn_p : ∀ p ∈ b₁.primeFactors, 0 ≤
      (1 + 2 * (((p : ℝ) ^ 3 + 1) / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) *
        (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))⁻¹ := fun p hp ↦ by
    have := prime_poly_pos (Nat.prime_of_mem_primeFactors hp); positivity
  have hle_p : ∀ p ∈ b₁.primeFactors,
      (1 + 2 * (((p : ℝ) ^ 3 + 1) / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) *
        (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))⁻¹ ≤ 2 * ((p : ℝ) + 3 / 2) := by
    intro p hp; have hden := prime_poly_pos (Nat.prime_of_mem_primeFactors hp)
    rw [show 1 + 2 * (((p : ℝ) ^ 3 + 1) / ((p : ℝ) ^ 2 - (p : ℝ) + 1)) = 2 * ((p : ℝ) + 3 / 2) by
      rw [show (p : ℝ) ^ 3 + 1 = ((p : ℝ) + 1) * ((p : ℝ) ^ 2 - (p : ℝ) + 1) by ring,
        mul_div_cancel_right₀ _ hden.ne']; ring]
    exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  have hb₁_prod :
      (∏ p ∈ b₁.primeFactors, (1 + 2 * (((p : ℝ) ^ 3 + 1) / ((p : ℝ) ^ 2 - (p : ℝ) + 1))) *
        (1 + 2 / ((p : ℝ) ^ 2 - (p : ℝ) + 1))⁻¹) ≤
        (tauK 2 b₁ : ℝ) * ∏ p ∈ b₁.primeFactors, ((p : ℝ) + 3 / 2) := by
    refine (Finset.prod_le_prod₀ hnn_p hle_p).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      tauK_eq_pow_card_primeFactors_of_squarefree 2 (hP.squarefree_of_dvd hb₁)]
    push_cast; rfl
  exact (mul_le_mul hP_prod hb₁_prod (Finset.prod_nonneg hnn_p) (Real.exp_pos 2).le).trans_eq
    (by ring)

/-- Upper bound for `sieveQuadraticW` when $|\lambda_d| \le 1$ for all $d \mid P$. -/
theorem sieveQuadraticW_le_appendix_bound {P : ℕ} (hP : Squarefree P) {lam : ℕ → ℝ}
    (hlam : ∀ d ∈ P.divisors, |lam d| ≤ 1) :
    sieveQuadraticW P lam ≤
      Real.exp (9 / 2) * sieveV P *
        ∑ b ∈ P.divisors,
          |divisorTheta lam b| * ((tauK 2 b : ℝ) / (b : ℝ)) *
            ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ))) := by
  have hsum_nn : 0 ≤ ∑ b ∈ P.divisors,
      |divisorTheta lam b| * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
        appendixPsi P b :=
    Finset.sum_nonneg fun b _ ↦ mul_nonneg
      (mul_nonneg (abs_nonneg _) (prod_prime_poly_inv_nonneg b)) (appendixPsi_nonneg P b)
  have hterm : ∀ b ∈ P.divisors,
      |divisorTheta lam b| * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
          appendixPsi P b ≤
        Real.exp (7 / 2) * (|divisorTheta lam b| * ((tauK 2 b : ℝ) / (b : ℝ)) *
          ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ)))) := by
    intro b hb; have hbP := Nat.dvd_of_mem_divisors hb
    have hb_eq : (b : ℝ)⁻¹ = ∏ p ∈ b.primeFactors, (p : ℝ)⁻¹ := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hbP)]
      rw [Nat.cast_prod, Finset.prod_inv_distrib]
    have hratio : ∀ p ∈ b.primeFactors, ((p : ℝ) + 3 / 2) / ((p : ℝ) ^ 2 - (p : ℝ) + 1) ≤
        (1 + 3 / (2 * (p : ℝ) * ((p : ℝ) - 1))) * ((p : ℝ)⁻¹ * (1 + 5 / (2 * (p : ℝ)))) := by
      intro p hp; have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      rw [show (1 + 3 / (2 * (p : ℝ) * ((p : ℝ) - 1))) * ((p : ℝ)⁻¹ * (1 + 5 / (2 * (p : ℝ)))) =
            ((2 * (p : ℝ) * ((p : ℝ) - 1) + 3) * (2 * (p : ℝ) + 5)) /
              (4 * (p : ℝ) ^ 3 * ((p : ℝ) - 1)) by field_simp [hp0.ne', hpm1.ne']; ring,
        div_le_div_iff₀ (prime_poly_pos hpp) (by positivity)]
      have : ((p : ℝ) + 3 / 2) * (4 * (p : ℝ) ^ 3 * ((p : ℝ) - 1)) +
            (25 * (p : ℝ) ^ 2 - 19 * (p : ℝ) + 15) =
          (2 * (p : ℝ) * ((p : ℝ) - 1) + 3) * (2 * (p : ℝ) + 5) *
            ((p : ℝ) ^ 2 - (p : ℝ) + 1) := by ring
      nlinarith
    have hprod1 : (∏ p ∈ b.primeFactors, ((p : ℝ) + 3 / 2) / ((p : ℝ) ^ 2 - (p : ℝ) + 1)) ≤
        (∏ p ∈ b.primeFactors, (1 + 3 / (2 * (p : ℝ) * ((p : ℝ) - 1)))) *
          ((b : ℝ)⁻¹ * ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ)))) := by
      rw [hb_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun p hp ↦ div_nonneg (by positivity)
        (prime_poly_pos (Nat.prime_of_mem_primeFactors hp)).le) hratio
    have hprod_exp :
        (∏ p ∈ b.primeFactors, (1 + 3 / (2 * (p : ℝ) * ((p : ℝ) - 1)))) ≤ Real.exp (3 / 2) := by
      rw [show (∏ p ∈ b.primeFactors, (1 + 3 / (2 * (p : ℝ) * ((p : ℝ) - 1)))) =
          ∏ p ∈ b.primeFactors, (1 + (3 / 2) / ((p : ℝ) * ((p : ℝ) - 1))) from
        Finset.prod_congr rfl fun _ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring]
      exact prod_one_add_div_mul_pred_le_exp
        (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) (by norm_num)
    calc _ ≤ |divisorTheta lam b| * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
            (Real.exp 2 * (tauK 2 b : ℝ) * ∏ p ∈ b.primeFactors, ((p : ℝ) + 3 / 2)) := by
          have := prod_prime_poly_inv_nonneg b; have := appendixPsi_le hP hbP; gcongr
      _ = Real.exp 2 * (|divisorTheta lam b| * (tauK 2 b : ℝ) *
            ∏ p ∈ b.primeFactors, ((p : ℝ) + 3 / 2) / ((p : ℝ) ^ 2 - (p : ℝ) + 1)) := by
          simp only [div_eq_mul_inv, Finset.prod_mul_distrib]; ring
      _ ≤ Real.exp 2 * (|divisorTheta lam b| * (tauK 2 b : ℝ) *
            (Real.exp (3 / 2) * ((b : ℝ)⁻¹ * ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ)))))) := by
          have : 0 ≤ |divisorTheta lam b| * (tauK 2 b : ℝ) := by positivity
          gcongr
          exact hprod1.trans (mul_le_mul_of_nonneg_right hprod_exp
            (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)))
      _ = Real.exp (7 / 2) * (|divisorTheta lam b| * ((tauK 2 b : ℝ) / (b : ℝ)) *
            ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ)))) := by
          rw [show (7 / 2 : ℝ) = 2 + 3 / 2 by norm_num, Real.exp_add, div_eq_mul_inv]; ring
  calc sieveQuadraticW P lam
      ≤ sieveV0 P * sieveV P ^ 2 * ∑ b ∈ P.divisors,
          |divisorTheta lam b| * (∏ p ∈ b.primeFactors, ((p : ℝ) ^ 2 - (p : ℝ) + 1)⁻¹) *
            appendixPsi P b := sieveQuadraticW_le_mul_sum_appendixPsi hP hlam
    _ ≤ Real.exp 1 * sieveV P * _ :=
        mul_le_mul_of_nonneg_right (sieveV0_mul_sieveV_sq_le_exp_one_mul_sieveV P) hsum_nn
    _ ≤ Real.exp 1 * sieveV P * (Real.exp (7 / 2) * ∑ b ∈ P.divisors,
          |divisorTheta lam b| * ((tauK 2 b : ℝ) / (b : ℝ)) *
            ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm)
          (mul_nonneg (Real.exp_pos 1).le (sieveV_nonneg P))
    _ = _ := by rw [show (9 / 2 : ℝ) = 1 + 7 / 2 by norm_num, Real.exp_add]; ring

end Papers.arxiv_2607_05707

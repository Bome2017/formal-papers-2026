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

public import PaperLib.NumberTheory.Sieve.BetaSieve
public import PaperLib.NumberTheory.Sieve.Basic
public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
public import Mathlib.Data.Nat.Totient

/-!
# Sieve Weights, Divisor Transforms, and Trial Functions for `arXiv:2607.05707`

Core definitions and basic structural API for John B. Friedlander's *A weaker but simpler sieve
inequality* (`arXiv:2607.05707`, `atlett.tex`), using standard
Lean axioms:

- **Sieve modulus**: `sievePrimes` and `sieveProd`
  ($P(z) = \prod_{p \in \mathcal{P},\, p < z} p$).
- **Divisor-sum transforms**: `divisorTheta` ($\theta_m = \sum_{d \mid m} \lambda_d$) and
  `shiftedDivisorTheta` ($\theta_\delta(\alpha) = \sum_{m \mid \delta} \lambda_{m\alpha}$).
- **Quadratic sieve sums**: `sieveQuadraticW` ($W$) and `sieveQuadraticU` ($U$), together with
  nonnegativity and the comparison $U \le W$.
- **Divisor functions and admissibility**: `tauK` ($\tau_k$), `tauK_isMultiplicative`,
  `tauK_mul_of_coprime`, and `SatisfiesDivisorBound`.
- **Selberg $\Lambda^2$ optimal weights and trial multiplicative functions**: `selbergOptRho`,
  `selbergTrialF`, and `selbergTrialFPrime`.
-/

public section

namespace Papers.arxiv_2607_05707

/-! ### Sieve Primes and Sieve Modulus $P(z)$ -/

/-- Finite set of primes in `Pset` strictly below the cutoff $z \in \mathbb{R}$. -/
noncomputable def sievePrimes (Pset : Set ℕ) (z : ℝ) : Finset ℕ := by
  classical exact (Finset.range ⌈z⌉₊).filter (fun p ↦ p ∈ Pset ∧ p.Prime)

/-- Membership characterization for `sievePrimes`. -/
theorem mem_sievePrimes_iff {Pset : Set ℕ} {z : ℝ} {p : ℕ} :
    p ∈ sievePrimes Pset z ↔ p ∈ Pset ∧ p.Prime ∧ (p : ℝ) < z := by
  classical
  dsimp only [sievePrimes]
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

/-- Definitional formula for `sievePrimes`. -/
theorem sievePrimes_def (Pset : Set ℕ) (z : ℝ) [DecidablePred (· ∈ Pset)] :
    sievePrimes Pset z = (Finset.range ⌈z⌉₊).filter (fun p ↦ p ∈ Pset ∧ p.Prime) := by
  ext p
  rw [mem_sievePrimes_iff, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

/-- Every element of `sievePrimes Pset z` is prime. -/
theorem prime_of_mem_sievePrimes {Pset : Set ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ sievePrimes Pset z) : p.Prime :=
  (mem_sievePrimes_iff.mp hp).2.1

/-- Every element of `sievePrimes Pset z` satisfies $(p : \mathbb{R}) < z$. -/
theorem lt_of_mem_sievePrimes {Pset : Set ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ sievePrimes Pset z) : (p : ℝ) < z :=
  (mem_sievePrimes_iff.mp hp).2.2

/-- Monotonicity of `sievePrimes Pset z` in the cutoff $z$. -/
theorem sievePrimes_mono (Pset : Set ℕ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    sievePrimes Pset z₁ ⊆ sievePrimes Pset z₂ := by
  intro p hp
  rw [mem_sievePrimes_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans_le hz⟩

/-- Sieve modulus $P(z) = \prod_{p \in \mathcal{P},\, p < z} p$. -/
noncomputable def sieveProd (Pset : Set ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ sievePrimes Pset z, p

/-- Definitional formula for `sieveProd`. -/
theorem sieveProd_def (Pset : Set ℕ) (z : ℝ) :
    sieveProd Pset z = ∏ p ∈ sievePrimes Pset z, p := by
  rfl

/-- Positivity of `sieveProd Pset z`. -/
theorem sieveProd_pos (Pset : Set ℕ) (z : ℝ) : 0 < sieveProd Pset z := by
  rw [sieveProd_def]
  exact Finset.prod_pos fun p hp ↦ (prime_of_mem_sievePrimes hp).pos

/-- Non-vanishing of `sieveProd Pset z`. -/
theorem sieveProd_ne_zero (Pset : Set ℕ) (z : ℝ) : sieveProd Pset z ≠ 0 :=
  (sieveProd_pos Pset z).ne'

/-- The sieve modulus `sieveProd Pset z` is squarefree. -/
theorem squarefree_sieveProd (Pset : Set ℕ) (z : ℝ) : Squarefree (sieveProd Pset z) := by
  rw [sieveProd_def]
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime_of_mem_sievePrimes hp) (prime_of_mem_sievePrimes hq)).mpr hpq))
    fun p hp ↦ (prime_of_mem_sievePrimes hp).squarefree

/-- The prime factors of `sieveProd Pset z` are precisely `sievePrimes Pset z`. -/
theorem primeFactors_sieveProd (Pset : Set ℕ) (z : ℝ) :
    (sieveProd Pset z).primeFactors = sievePrimes Pset z := by
  rw [sieveProd_def]
  exact Nat.primeFactors_prod fun p hp ↦ prime_of_mem_sievePrimes hp

/-- Membership characterization for `(sieveProd Pset z).primeFactors`. -/
theorem mem_primeFactors_sieveProd_iff {Pset : Set ℕ} {z : ℝ} {p : ℕ} :
    p ∈ (sieveProd Pset z).primeFactors ↔ p ∈ Pset ∧ p.Prime ∧ (p : ℝ) < z := by
  rw [primeFactors_sieveProd, mem_sievePrimes_iff]

/-- Every prime factor of `sieveProd Pset z` satisfies $(p : \mathbb{R}) < z$. -/
theorem lt_of_mem_primeFactors_sieveProd {Pset : Set ℕ} {z : ℝ} {p : ℕ}
    (hp : p ∈ (sieveProd Pset z).primeFactors) : (p : ℝ) < z :=
  (mem_primeFactors_sieveProd_iff.mp hp).2.2

/-- Characterization of prime divisors of `sieveProd Pset z`. -/
theorem dvd_sieveProd_iff_of_prime {Pset : Set ℕ} {z : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∣ sieveProd Pset z ↔ p ∈ Pset ∧ (p : ℝ) < z := by
  have hmem : p ∈ (sieveProd Pset z).primeFactors ↔ p ∣ sieveProd Pset z :=
    ⟨fun h ↦ (Nat.mem_primeFactors.mp h).2.1,
      fun h ↦ Nat.mem_primeFactors.mpr ⟨hp, h, sieveProd_ne_zero Pset z⟩⟩
  rw [← hmem, mem_primeFactors_sieveProd_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hp, h.2⟩⟩

/-! ### Divisor-Sum Transforms $\theta_m$ and $\theta_\delta(\alpha)$ -/

/-- Divisor-sum transform $\theta_m = \sum_{d \mid m} \lambda_d$. -/
def divisorTheta (lam : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, lam d

/-- Definitional formula for `divisorTheta`. -/
theorem divisorTheta_def (lam : ℕ → ℝ) (m : ℕ) :
    divisorTheta lam m = ∑ d ∈ m.divisors, lam d := by
  rfl

/-- Evaluation of `divisorTheta` at $0$. -/
@[simp]
theorem divisorTheta_zero (lam : ℕ → ℝ) : divisorTheta lam 0 = 0 := by
  simp [divisorTheta_def]

/-- Evaluation of `divisorTheta` at $1$. -/
@[simp]
theorem divisorTheta_one (lam : ℕ → ℝ) : divisorTheta lam 1 = lam 1 := by
  simp [divisorTheta_def]

/-- Additivity of `divisorTheta` in the coefficient sequence. -/
theorem divisorTheta_add (lam₁ lam₂ : ℕ → ℝ) (m : ℕ) :
    divisorTheta (fun d ↦ lam₁ d + lam₂ d) m = divisorTheta lam₁ m + divisorTheta lam₂ m := by
  simp [divisorTheta_def, Finset.sum_add_distrib]

/-- Scalar homogeneity of `divisorTheta` in the coefficient sequence. -/
theorem divisorTheta_smul (c : ℝ) (lam : ℕ → ℝ) (m : ℕ) :
    divisorTheta (fun d ↦ c * lam d) m = c * divisorTheta lam m := by
  simp [divisorTheta_def, Finset.mul_sum]

/-- Trivial bound $|\theta_m| \le \tau(m)$ whenever $|\lambda_d| \le 1$ on divisors of $m$. -/
theorem abs_divisorTheta_le_card_divisors {lam : ℕ → ℝ} {m : ℕ}
    (hlam : ∀ d ∈ m.divisors, |lam d| ≤ 1) :
    |divisorTheta lam m| ≤ (m.divisors.card : ℝ) := by
  rw [divisorTheta_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ d ∈ m.divisors, |lam d| ≤ ∑ _d ∈ m.divisors, (1 : ℝ) :=
      Finset.sum_le_sum hlam
    _ = (m.divisors.card : ℝ) := by simp

/-- Nonnegativity of `divisorTheta` for upper beta-sieve weights on squarefree moduli. -/
theorem divisorTheta_betaSieveWeight_true_nonneg {P : ℕ} (hP : Squarefree P) (D β : ℝ)
    (b : ℕ) : 0 ≤ divisorTheta (Nat.betaSieveWeight true P D β) b := by
  rw [divisorTheta_def]
  exact (Nat.isUpperMoebius_betaSieveWeight_true hP D β).sum_divisors_nonneg b

/-- Nonpositivity of `divisorTheta` for lower beta-sieve weights on divisors $b \ge 2$ of $P$. -/
theorem divisorTheta_betaSieveWeight_false_nonpos {P b : ℕ} {D β : ℝ} (hP : Squarefree P)
    (hbP : b ∣ P) (hb2 : 2 ≤ b) :
    divisorTheta (Nat.betaSieveWeight false P D β) b ≤ 0 := by
  rw [divisorTheta_def]
  exact Nat.sum_divisors_betaSieveWeight_false_nonpos hP hbP hb2

/-- Shifted divisor-sum transform
$\theta_\delta(\alpha) = \sum_{m \mid \delta} \lambda_{m\alpha}$. -/
def shiftedDivisorTheta (lam : ℕ → ℝ) (α δ : ℕ) : ℝ :=
  ∑ m ∈ δ.divisors, lam (m * α)

/-- Definitional formula for `shiftedDivisorTheta`. -/
theorem shiftedDivisorTheta_def (lam : ℕ → ℝ) (α δ : ℕ) :
    shiftedDivisorTheta lam α δ = ∑ m ∈ δ.divisors, lam (m * α) := by
  rfl

/-- Evaluation of `shiftedDivisorTheta` at $\delta = 0$. -/
@[simp]
theorem shiftedDivisorTheta_zero_right (lam : ℕ → ℝ) (α : ℕ) :
    shiftedDivisorTheta lam α 0 = 0 := by
  simp [shiftedDivisorTheta_def]

/-- Evaluation of `shiftedDivisorTheta` at $\delta = 1$. -/
@[simp]
theorem shiftedDivisorTheta_one_right (lam : ℕ → ℝ) (α : ℕ) :
    shiftedDivisorTheta lam α 1 = lam α := by
  simp [shiftedDivisorTheta_def]

/-- Reduction of `shiftedDivisorTheta` at $\alpha = 1$ to `divisorTheta`. -/
@[simp]
theorem shiftedDivisorTheta_one_left (lam : ℕ → ℝ) (δ : ℕ) :
    shiftedDivisorTheta lam 1 δ = divisorTheta lam δ := by
  simp [shiftedDivisorTheta_def, divisorTheta_def]

/-! ### Quadratic Sieve Sums $W$ and $U$ -/

/-- Quadratic sieve sum
$W = \sum_{d \mid P} d \bigl(\sum_{m \mid P,\, d \mid m} \lambda_m / m\bigr)^2$. -/
noncomputable def sieveQuadraticW (P : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P.divisors, (d : ℝ) * (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) ^ 2

/-- Definitional formula for `sieveQuadraticW`. -/
theorem sieveQuadraticW_def (P : ℕ) (lam : ℕ → ℝ) :
    sieveQuadraticW P lam =
      ∑ d ∈ P.divisors,
        (d : ℝ) * (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) ^ 2 := by
  rfl

/-- Euler-totient quadratic sieve sum
$U = \sum_{d \mid P} \varphi(d) \bigl(\sum_{m \mid P,\, d \mid m} \lambda_m / m\bigr)^2$. -/
noncomputable def sieveQuadraticU (P : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P.divisors, (d.totient : ℝ) * (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) ^ 2

/-- Definitional formula for `sieveQuadraticU`. -/
theorem sieveQuadraticU_def (P : ℕ) (lam : ℕ → ℝ) :
    sieveQuadraticU P lam =
      ∑ d ∈ P.divisors,
        (d.totient : ℝ) * (∑ m ∈ P.divisors with d ∣ m, lam m / (m : ℝ)) ^ 2 := by
  rfl

/-- Nonnegativity of `sieveQuadraticW`. -/
theorem sieveQuadraticW_nonneg (P : ℕ) (lam : ℕ → ℝ) : 0 ≤ sieveQuadraticW P lam := by
  rw [sieveQuadraticW_def]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)

/-- Nonnegativity of `sieveQuadraticU`. -/
theorem sieveQuadraticU_nonneg (P : ℕ) (lam : ℕ → ℝ) : 0 ≤ sieveQuadraticU P lam := by
  rw [sieveQuadraticU_def]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Pointwise comparison $U \le W$ via $\varphi(d) \le d$. -/
theorem sieveQuadraticU_le_sieveQuadraticW (P : ℕ) (lam : ℕ → ℝ) :
    sieveQuadraticU P lam ≤ sieveQuadraticW P lam := by
  rw [sieveQuadraticU_def, sieveQuadraticW_def]
  exact Finset.sum_le_sum fun d _ ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (sq_nonneg _)

/-! ### Higher-Order Divisor Functions $\tau_k$ and Divisor Bounds -/

/-- $k$-fold divisor function $\tau_k(d) = (\zeta^k)(d)$. -/
def tauK (k d : ℕ) : ℕ :=
  ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) d

/-- Definitional formula for `tauK`. -/
theorem tauK_def (k d : ℕ) :
    tauK k d = ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) d := by
  rfl

/-- Evaluation of `tauK` at $d = 0$. -/
@[simp]
theorem tauK_zero_right (k : ℕ) : tauK k 0 = 0 :=
  ArithmeticFunction.map_zero

/-- Evaluation of `tauK` at $d = 1$. -/
@[simp]
theorem tauK_one_right (k : ℕ) : tauK k 1 = 1 :=
  (ArithmeticFunction.isMultiplicative_zeta.pow).map_one

/-- Evaluation of `tauK` at $k = 0$. -/
@[simp]
theorem tauK_zero_left (d : ℕ) : tauK 0 d = if d = 1 then 1 else 0 := by
  rw [tauK_def, pow_zero, ArithmeticFunction.one_apply]

/-- Evaluation of `tauK` at $k = 1$. -/
theorem tauK_one_left (d : ℕ) : tauK 1 d = if d = 0 then 0 else 1 := by
  rw [tauK_def, pow_one, ArithmeticFunction.zeta_apply]

/-- Identification of $\tau_2(d)$ with the number of divisors of $d$. -/
theorem tauK_two_eq_card_divisors (d : ℕ) : tauK 2 d = d.divisors.card := by
  rw [tauK_def, pow_two, ArithmeticFunction.zeta_mul_apply]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · refine (Finset.sum_congr (g := fun _ ↦ 1) rfl fun a ha ↦ ?_).trans (by simp)
    rw [ArithmeticFunction.zeta_apply, ite_eq_right_iff.mpr fun h ↦ absurd h
      (Nat.pos_of_mem_divisors ha).ne']

/-- Identification of $\tau_3(d)$ with `Nat.tauThree d`. -/
theorem tauK_three_eq_tauThree (d : ℕ) : tauK 3 d = Nat.tauThree d := by
  rw [tauK_def, Nat.tauThree_def]

/-- Multiplicativity of the arithmetic function $\zeta^k$. -/
theorem tauK_isMultiplicative (k : ℕ) :
    ArithmeticFunction.IsMultiplicative ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k) :=
  ArithmeticFunction.isMultiplicative_zeta.pow

/-- Coprime multiplicativity of `tauK k`. -/
theorem tauK_mul_of_coprime (k : ℕ) {m n : ℕ} (hcop : m.Coprime n) :
    tauK k (m * n) = tauK k m * tauK k n :=
  (tauK_isMultiplicative k).map_mul_of_coprime hcop

/-- Multiplicativity of `tauK k` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_tauK (k P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P (tauK k) :=
  ⟨tauK_one_right k, fun _ _ _ _ hcop ↦ tauK_mul_of_coprime k hcop⟩

/-- At any prime $p$, $\tau_k(p) = k$. -/
theorem tauK_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : tauK k p = k := by
  induction k with
  | zero => simp [hp.ne_one]
  | succ k ih =>
    rw [tauK_def, pow_succ, ArithmeticFunction.mul_zeta_apply, hp.divisors,
      Finset.sum_pair hp.one_lt.ne, ← tauK_def, ← tauK_def, tauK_one_right, ih]
    omega

/-- On any squarefree integer $d$, $\tau_k(d) = k^{\omega(d)}$. -/
theorem tauK_eq_pow_card_primeFactors_of_squarefree (k : ℕ) {d : ℕ} (hd : Squarefree d) :
    tauK k d = k ^ d.primeFactors.card := by
  have hpr : tauK k d = ∏ p ∈ d.primeFactors, tauK k p := by
    rw [tauK_def]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    exact (tauK_isMultiplicative k).map_prod_of_subset_primeFactors d d.primeFactors subset_rfl
  rw [hpr, Finset.prod_congr rfl fun p hp ↦ tauK_prime k (Nat.prime_of_mem_primeFactors hp),
    Finset.prod_const]

/-- Divisor-function growth condition on sieve weights $\lambda_d$: $\lambda_1 = 1$ and
$|\lambda_d| \le \tau_k(d)$ for $1 \le d \le D$. -/
def SatisfiesDivisorBound (D : ℝ) (k : ℕ) (lam : ℕ → ℝ) : Prop :=
  lam 1 = 1 ∧ ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ D → |lam d| ≤ (tauK k d : ℝ)

/-- Logical characterization of `SatisfiesDivisorBound`. -/
@[simp]
theorem satisfiesDivisorBound_iff (D : ℝ) (k : ℕ) (lam : ℕ → ℝ) :
    SatisfiesDivisorBound D k lam ↔
      lam 1 = 1 ∧ ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ D → |lam d| ≤ (tauK k d : ℝ) := by
  rfl

/-- Every beta-sieve weight satisfies `SatisfiesDivisorBound D 1`. -/
theorem betaSieveWeight_satisfiesDivisorBound (upper : Bool) (P : ℕ) (D β : ℝ) :
    SatisfiesDivisorBound D 1 (Nat.betaSieveWeight upper P D β) := by
  refine ⟨Nat.betaSieveWeight_one upper P D β, fun d hd _ ↦ ?_⟩
  rw [tauK_one_left, ite_eq_right_iff.mpr (by omega), Nat.cast_one]
  exact Nat.abs_betaSieveWeight_le_one upper P D β d

/-! ### Selberg Optimal Constituents $\rho_d$ and Trial Multiplicative Function $f$ -/

/-- Selberg $\Lambda^2$-sieve optimal constituent weight $\rho_d$ truncated at $y$. -/
noncomputable def selbergOptRho (P : ℕ) (y : ℝ) (f' f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∣ P ∧ (d : ℝ) ≤ y then
    (ArithmeticFunction.moebius d : ℝ) * f d *
      (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ d ∣ δ), 1 / f' δ) /
      (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ)
  else 0

/-- Definitional formula for `selbergOptRho`. -/
theorem selbergOptRho_def (P : ℕ) (y : ℝ) (f' f : ℕ → ℝ) (d : ℕ) :
    selbergOptRho P y f' f d =
      if d ∣ P ∧ (d : ℝ) ≤ y then
        (ArithmeticFunction.moebius d : ℝ) * f d *
          (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y ∧ d ∣ δ), 1 / f' δ) /
          (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ)
      else 0 := by
  rfl

/-- Evaluation of `selbergOptRho` at $d = 0$. -/
@[simp]
theorem selbergOptRho_zero (P : ℕ) (y : ℝ) (f' f : ℕ → ℝ) :
    selbergOptRho P y f' f 0 = 0 := by
  simp [selbergOptRho_def]

/-- Vanishing of `selbergOptRho` outside divisors of $P$. -/
theorem selbergOptRho_of_not_dvd {P : ℕ} {y : ℝ} {f' f : ℕ → ℝ} {d : ℕ} (hd : ¬ d ∣ P) :
    selbergOptRho P y f' f d = 0 := by
  simp [selbergOptRho_def, hd]

/-- Vanishing of `selbergOptRho` above the truncation cutoff $y$. -/
theorem selbergOptRho_of_gt {P : ℕ} {y : ℝ} {f' f : ℕ → ℝ} {d : ℕ} (hd : y < (d : ℝ)) :
    selbergOptRho P y f' f d = 0 := by
  simp [selbergOptRho_def, not_le.mpr hd]

/-- Normalization $\rho_1 = 1$ of `selbergOptRho` when $1 \le y$, $f(1) = 1$, and the
denominator sum is nonzero. -/
theorem selbergOptRho_one {P : ℕ} {y : ℝ} {f' f : ℕ → ℝ} (hy : 1 ≤ y)
    (hden : (∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / f' δ) ≠ 0)
    (hf1 : f 1 = 1) :
    selbergOptRho P y f' f 1 = 1 := by
  rw [selbergOptRho_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨one_dvd P, by simpa using hy⟩ h]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, hf1, one_mul, one_dvd, and_true]
  exact div_self hden

private noncomputable def prodPrimeFactorsPow (g : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, g p ^ d.factorization p

private theorem prodPrimeFactorsPow_mul_of_coprime (g : ℕ → ℝ) {m n : ℕ} (hcop : m.Coprime n) :
    prodPrimeFactorsPow g (m * n) = prodPrimeFactorsPow g m * prodPrimeFactorsPow g n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [prodPrimeFactorsPow]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [prodPrimeFactorsPow]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  simp only [prodPrimeFactorsPow, hmn0, hm0, hn0, ↓reduceIte]
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpn : p ∉ n.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul hm0 hn0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpn (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩), add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpm : p ∉ m.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    rw [Nat.factorization_mul hm0 hn0, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hpm (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩), zero_add]

/-- Selberg's trial multiplicative function $f$, equal to $3/2$ at primes $p < 5$ and $p/4$ at
primes $p \ge 5$. -/
noncomputable def selbergTrialF (d : ℕ) : ℝ :=
  if d = 0 then 0 else
    ∏ p ∈ d.primeFactors, (if p < 5 then (3 / 2 : ℝ) else (p : ℝ) / 4) ^ (d.factorization p)

/-- Definitional formula for `selbergTrialF`. -/
theorem selbergTrialF_def (d : ℕ) :
    selbergTrialF d =
      if d = 0 then 0 else
        ∏ p ∈ d.primeFactors,
          (if p < 5 then (3 / 2 : ℝ) else (p : ℝ) / 4) ^ (d.factorization p) := by
  rfl

/-- Partner multiplicative function $f'$ satisfying $f'(p) = f(p) - 1$ at primes for
`selbergTrialF`. -/
noncomputable def selbergTrialFPrime (d : ℕ) : ℝ :=
  if d = 0 then 0 else
    ∏ p ∈ d.primeFactors,
      (if p < 5 then (1 / 2 : ℝ) else (p : ℝ) / 4 - 1) ^ (d.factorization p)

/-- Definitional formula for `selbergTrialFPrime`. -/
theorem selbergTrialFPrime_def (d : ℕ) :
    selbergTrialFPrime d =
      if d = 0 then 0 else
        ∏ p ∈ d.primeFactors,
          (if p < 5 then (1 / 2 : ℝ) else (p : ℝ) / 4 - 1) ^ (d.factorization p) := by
  rfl

/-- Evaluation of `selbergTrialF` at $0$. -/
@[simp]
theorem selbergTrialF_zero : selbergTrialF 0 = 0 := by
  simp [selbergTrialF_def]

/-- Evaluation of `selbergTrialF` at $1$. -/
@[simp]
theorem selbergTrialF_one : selbergTrialF 1 = 1 := by
  simp [selbergTrialF_def]

/-- Evaluation of `selbergTrialFPrime` at $0$. -/
@[simp]
theorem selbergTrialFPrime_zero : selbergTrialFPrime 0 = 0 := by
  simp [selbergTrialFPrime_def]

/-- Evaluation of `selbergTrialFPrime` at $1$. -/
@[simp]
theorem selbergTrialFPrime_one : selbergTrialFPrime 1 = 1 := by
  simp [selbergTrialFPrime_def]

/-- Evaluation of `selbergTrialF` at a prime $p$. -/
theorem selbergTrialF_prime {p : ℕ} (hp : p.Prime) :
    selbergTrialF p = if p < 5 then (3 / 2 : ℝ) else (p : ℝ) / 4 := by
  rw [selbergTrialF_def, ite_eq_right_iff.mpr (by exact absurd · hp.ne_zero),
    hp.primeFactors, Finset.prod_singleton, hp.factorization_self, pow_one]

/-- Evaluation of `selbergTrialFPrime` at a prime $p$. -/
theorem selbergTrialFPrime_prime {p : ℕ} (hp : p.Prime) :
    selbergTrialFPrime p = if p < 5 then (1 / 2 : ℝ) else (p : ℝ) / 4 - 1 := by
  rw [selbergTrialFPrime_def, ite_eq_right_iff.mpr (by exact absurd · hp.ne_zero),
    hp.primeFactors, Finset.prod_singleton, hp.factorization_self, pow_one]

/-- Strict positivity of `selbergTrialF d` for $d \ne 0$. -/
theorem selbergTrialF_pos {d : ℕ} (hd : d ≠ 0) : 0 < selbergTrialF d := by
  rw [selbergTrialF_def, ite_eq_right_iff.mpr (by exact absurd · hd)]
  refine Finset.prod_pos fun p hp ↦ pow_pos ?_ _
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

/-- Strict positivity of `selbergTrialFPrime d` for $d \ne 0$. -/
theorem selbergTrialFPrime_pos {d : ℕ} (hd : d ≠ 0) : 0 < selbergTrialFPrime d := by
  rw [selbergTrialFPrime_def, ite_eq_right_iff.mpr (by exact absurd · hd)]
  refine Finset.prod_pos fun p hp ↦ pow_pos ?_ _
  split_ifs with hlt
  · norm_num
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_lt hlt
    linarith

/-- Lower bound $1 < f(p)$ for every prime $p$. -/
theorem one_lt_selbergTrialF_prime {p : ℕ} (hp : p.Prime) : 1 < selbergTrialF p := by
  rw [selbergTrialF_prime hp]
  split_ifs with hlt
  · norm_num
  · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_lt hlt
    linarith

/-- Relation $f'(p) = f(p) - 1$ for every prime $p$. -/
theorem selbergTrialFPrime_prime_eq_sub_one {p : ℕ} (hp : p.Prime) :
    selbergTrialFPrime p = selbergTrialF p - 1 := by
  rw [selbergTrialFPrime_prime hp, selbergTrialF_prime hp]
  split_ifs <;> norm_num

/-- Coprime multiplicativity of `selbergTrialF`. -/
theorem selbergTrialF_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    selbergTrialF (m * n) = selbergTrialF m * selbergTrialF n := by
  simpa [selbergTrialF_def, prodPrimeFactorsPow] using
    prodPrimeFactorsPow_mul_of_coprime
      (fun p ↦ if p < 5 then (3 / 2 : ℝ) else (p : ℝ) / 4) hcop

/-- Coprime multiplicativity of `selbergTrialFPrime`. -/
theorem selbergTrialFPrime_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    selbergTrialFPrime (m * n) = selbergTrialFPrime m * selbergTrialFPrime n := by
  simpa [selbergTrialFPrime_def, prodPrimeFactorsPow] using
    prodPrimeFactorsPow_mul_of_coprime
      (fun p ↦ if p < 5 then (1 / 2 : ℝ) else (p : ℝ) / 4 - 1) hcop

/-- Multiplicativity of `selbergTrialF` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_selbergTrialF (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P selbergTrialF :=
  ⟨selbergTrialF_one, fun _ _ _ _ hcop ↦ selbergTrialF_mul_of_coprime hcop⟩

/-- Multiplicativity of `selbergTrialFPrime` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_selbergTrialFPrime (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P selbergTrialFPrime :=
  ⟨selbergTrialFPrime_one, fun _ _ _ _ hcop ↦ selbergTrialFPrime_mul_of_coprime hcop⟩

/-! ### Non-Vacuity and Boundary Checks -/

/-- Boundary evaluation of `sieveQuadraticW` at $P = 1$. -/
theorem sieveQuadraticW_one (lam : ℕ → ℝ) : sieveQuadraticW 1 lam = lam 1 ^ 2 := by
  simp [sieveQuadraticW_def]

/-- Boundary evaluation of `sieveQuadraticU` at $P = 1$. -/
theorem sieveQuadraticU_one (lam : ℕ → ℝ) : sieveQuadraticU 1 lam = lam 1 ^ 2 := by
  simp [sieveQuadraticU_def]

/-- Concrete witness for `sievePrimes`: all primes below $5$ are $\{2, 3\}$. -/
theorem sievePrimes_univ_five : sievePrimes Set.univ 5 = {2, 3} := by
  ext p
  rw [mem_sievePrimes_iff]
  simp only [Set.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hplt⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hlt5 : p < 5 := by exact_mod_cast hplt
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp (by decide)
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, by norm_num⟩
    · exact ⟨Nat.prime_three, by norm_num⟩

/-- Concrete evaluation `sieveProd {2} 3 = 2`. -/
theorem sieveProd_singleton_two : sieveProd {2} 3 = 2 := by
  have h2 : sievePrimes {2} 3 = {2} := by
    ext p
    rw [mem_sievePrimes_iff, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun ⟨h, _, _⟩ ↦ h, fun h ↦ by subst h; exact ⟨rfl, Nat.prime_two, by norm_num⟩⟩
  rw [sieveProd_def, h2, Finset.prod_singleton]

/-- Non-vacuity witness showing `sieveProd Pset z > 1` for $z \ge 2$. -/
theorem exists_sieveProd_gt_one : ∃ (Pset : Set ℕ) (z : ℝ), 2 ≤ z ∧ 1 < sieveProd Pset z :=
  ⟨{2}, 3, by norm_num, by rw [sieveProd_singleton_two]; decide⟩

end Papers.arxiv_2607_05707

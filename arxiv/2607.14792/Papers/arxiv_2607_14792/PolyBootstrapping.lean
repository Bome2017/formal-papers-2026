module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.SaddleGenFun
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Polynomial Bootstrapping Expansions for Saddlepoint Equations

Formalizes formal composition and recursive bootstrapping polynomial expansions (`\eqref{eqb_n}`,
`\eqref{eqb_nordred}`, `\eqref{eqb_ordre_d-1}`, `\eqref{eqbdnordred}`) in Sections 4.1.1 and 4.1.2
of `arXiv:2607.14792v1`.

## Main declarations

- `Papers.arxiv_2607_14792.HasPolyExpansion`,
  `Papers.arxiv_2607_14792.polyComp`, `Papers.arxiv_2607_14792.compPolyCoeff`,
  `Papers.arxiv_2607_14792.comp_polyExpansion`,
  `Papers.arxiv_2607_14792.compPolyCoeff_comparison`: Taylor composition of polynomial
  expansions and order-$d$ coefficient perturbation.
- `Papers.arxiv_2607_14792.saddlePoly`, `Papers.arxiv_2607_14792.saddleCoeff`,
  `Papers.arxiv_2607_14792.exists_saddlepoint_polyExpansion`,
  `Papers.arxiv_2607_14792.saddlepoint_polyExpansion_comparison`: recursive bootstrapping for
  $b_n = q_n \Phi(b_n)$.
- `Papers.arxiv_2607_14792.nonnegSaddleCoeff`, `Papers.arxiv_2607_14792.truncSaddleCoeff`,
  `Papers.arxiv_2607_14792.nonnegSaddleCoeff_two`,
  `Papers.arxiv_2607_14792.exists_nonneg_and_trunc_saddlepoint_polyExpansion`: explicit order-$2$
  and order-$d$ expansions of $b_n$ and $b_{d,n}$ with agreement below order $d$.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Sections 4.1.1–4.1.2
  (`\eqref{eqb_n}`, `\eqref{eqb_nordred}`, `\eqref{eqb_ordre_d-1}`, `\eqref{eqbdnordred}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology Finset Asymptotics
open scoped Nat

/-! ### 1. Polynomial bootstrapping expansions -/

section PolynomialBootstrapping

/-- A sequence $f$ admits a polynomial asymptotic expansion $\sum_{j=0}^m c_j q_n^j + o(q_n^m)$
as $n \to \infty$. -/
def HasPolyExpansion (f q : ℕ → ℝ) (m : ℕ) (c : ℕ → ℝ) : Prop :=
  (fun n ↦ f n - ∑ j ∈ Finset.range (m + 1), c j * q n ^ j) =o[atTop] fun n ↦ q n ^ m

/-- Definitional unfolding of `Papers.arxiv_2607_14792.HasPolyExpansion`. -/
theorem hasPolyExpansion_def (f q : ℕ → ℝ) (m : ℕ) (c : ℕ → ℝ) : HasPolyExpansion f q m c =
      ((fun n ↦ f n - ∑ j ∈ Finset.range (m + 1), c j * q n ^ j) =o[atTop]
        fun n ↦ q n ^ m) := by rfl

/-- Characterization of `Papers.arxiv_2607_14792.HasPolyExpansion`. -/
theorem hasPolyExpansion_iff (f q : ℕ → ℝ) (m : ℕ) (c : ℕ → ℝ) : HasPolyExpansion f q m c ↔
      (fun n ↦ f n - ∑ j ∈ Finset.range (m + 1), c j * q n ^ j) =o[atTop] fun n ↦ q n ^ m := by rfl

private lemma isLittleO_pow_atTop {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) {j k : ℕ} (h : k < j) :
    (fun n ↦ q n ^ j) =o[atTop] fun n ↦ q n ^ k := by
  have htend : Tendsto (fun n ↦ q n ^ (j - k)) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : j - k ≠ 0)] using hq.pow (j - k)
  have ho1 : (fun n ↦ q n ^ (j - k)) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    (isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mpr (by simpa using htend)
  refine ((isBigO_refl (fun n ↦ q n ^ k) atTop).mul_isLittleO ho1).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [← pow_add, Nat.add_sub_cancel' h.le])
    (Eventually.of_forall fun _ ↦ by dsimp only; ring)

private lemma isBigO_pow_atTop {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0)) {j k : ℕ} (h : k ≤ j) :
    (fun n ↦ q n ^ j) =O[atTop] fun n ↦ q n ^ k := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_atTop hq hlt).isBigO

/-- Congruence along eventually equal sequences for `HasPolyExpansion`. -/
theorem HasPolyExpansion.congr_eventuallyEq {f g q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hfg : f =ᶠ[atTop] g) (hf : HasPolyExpansion f q m c) : HasPolyExpansion g q m c := by
  rw [hasPolyExpansion_iff] at hf ⊢
  refine hf.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hfg] with n hn; rw [hn]

/-- Truncating a polynomial expansion from order $m$ to any $m' \le m$ when $q_n \to 0$. -/
theorem HasPolyExpansion.mono {f q : ℕ → ℝ} {m m' : ℕ} {c : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hm : m' ≤ m) (hf : HasPolyExpansion f q m c) :
    HasPolyExpansion f q m' c := by
  have htail : (fun n ↦ ∑ j ∈ Finset.Ico (m' + 1) (m + 1), c j * q n ^ j) =o[atTop]
      fun n ↦ q n ^ m' := (IsLittleO.sum (s := Finset.Ico (m' + 1) (m + 1)) fun j hj ↦
      (isLittleO_pow_atTop hq (Finset.mem_Ico.mp hj).1).const_mul_left (c j)).congr'
      (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((hf.trans_isBigO (isBigO_pow_atTop hq hm)).add htail).congr'
    (Eventually.of_forall fun _ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [← Finset.sum_range_add_sum_Ico _ (by omega : m' + 1 ≤ m + 1)]; ring

/-- Sum of two polynomial expansions of the same order. -/
theorem HasPolyExpansion.add {f g q : ℕ → ℝ} {m : ℕ} {c d : ℕ → ℝ}
    (hf : HasPolyExpansion f q m c) (hg : HasPolyExpansion g q m d) :
    HasPolyExpansion (fun n ↦ f n + g n) q m (fun j ↦ c j + d j) :=
  (IsLittleO.add hf hg).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; simp only [add_mul, Finset.sum_add_distrib]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Difference of two polynomial expansions of the same order. -/
theorem HasPolyExpansion.sub {f g q : ℕ → ℝ} {m : ℕ} {c d : ℕ → ℝ}
    (hf : HasPolyExpansion f q m c) (hg : HasPolyExpansion g q m d) :
    HasPolyExpansion (fun n ↦ f n - g n) q m (fun j ↦ c j - d j) :=
  (IsLittleO.sub hf hg).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; simp only [sub_mul, Finset.sum_sub_distrib]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Scalar multiple of a polynomial expansion. -/
theorem HasPolyExpansion.const_mul {f q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ} (a : ℝ)
    (hf : HasPolyExpansion f q m c) : HasPolyExpansion (fun n ↦ a * f n) q m (fun j ↦ a * c j) :=
  (hf.const_mul_left a).congr'
    (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc])
    (Eventually.of_forall fun _ ↦ rfl)

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- A polynomial expansion with $c_0 = 0$ and $q_n \to 0$ converges to $0$. -/
theorem HasPolyExpansion.tendsto_zero {f q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hc0 : c 0 = 0) (hf : HasPolyExpansion f q m c) :
    Tendsto f atTop (𝓝 0) := by
  have ho1 := (hf.trans_isBigO (isBigO_pow_atTop hq (Nat.zero_le m))).congr_right fun _ ↦
    (pow_zero _ : _ = (1 : ℝ))
  have hsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m + 1), c j * q n ^ j) atTop (𝓝 0) := by
    simp_rw [Finset.sum_range_succ', hc0, zero_mul, add_zero]
    simpa [zero_pow (Nat.succ_ne_zero _)] using tendsto_finset_sum (Finset.range m)
      (f := fun j n ↦ c (j + 1) * q n ^ (j + 1)) fun j _ ↦ tendsto_const_nhds.mul (hq.pow (j + 1))
  simpa using ((isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mp ho1).add hsum

/-- A polynomial expansion of order $m \ge 1$ with $c_0 = 0$ and $q_n \to 0$ satisfies
$f_n = O(q_n)$. -/
theorem HasPolyExpansion.isBigO_self {f q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hc0 : c 0 = 0) (hm : 1 ≤ m) (hf : HasPolyExpansion f q m c) :
    f =O[atTop] q := by
  have hrem := (hf.isBigO.trans (isBigO_pow_atTop hq hm)).congr_right fun _ ↦ pow_one _
  have hsum : (fun n ↦ ∑ j ∈ Finset.range (m + 1), c j * q n ^ j) =O[atTop] q :=
    (IsBigO.sum (s := Finset.range m) fun j _ ↦
      ((isBigO_pow_atTop hq (by omega : 1 ≤ j + 1)).congr_right
        fun _ ↦ pow_one _).const_mul_left (c (j + 1))).congr'
      (Eventually.of_forall fun _ ↦ by
        simp only [Finset.sum_apply, Finset.sum_range_succ', hc0, zero_mul, add_zero])
      (Eventually.of_forall fun _ ↦ rfl)
  refine (hrem.add hsum).congr_left fun _ ↦ by ring

/-- Dividing a polynomial expansion of order $m + 1$ with $c_0 = 0$ by $a q_n$ ($a \neq 0$,
$q_n \neq 0$ eventually) produces an order-$m$ expansion. -/
theorem HasPolyExpansion.div_const_mul {f q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hq_ne : ∀ᶠ n in atTop, q n ≠ 0) (hc0 : c 0 = 0)
    (hf : HasPolyExpansion f q (m + 1) c) :
    HasPolyExpansion (fun n ↦ f n / (a * q n)) q m (fun j ↦ c (j + 1) / a) := by
  rw [hasPolyExpansion_iff, isLittleO_iff]; intro ε hε
  filter_upwards [isLittleO_iff.mp hf (mul_pos hε (abs_pos.mpr ha)), hq_ne] with n hn hqn
  have hsum_eq : f n / (a * q n) - ∑ j ∈ Finset.range (m + 1), (c (j + 1) / a) * q n ^ j =
      (f n - ∑ k ∈ Finset.range (m + 2), c k * q n ^ k) / (a * q n) := by
    rw [Finset.sum_range_succ' (fun k ↦ c k * q n ^ k) (m + 1), hc0, zero_mul, add_zero]
    have hmul : a * q n * ∑ j ∈ Finset.range (m + 1), (c (j + 1) / a) * q n ^ j =
        ∑ j ∈ Finset.range (m + 1), c (j + 1) * q n ^ (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ]; field_simp [ha]
    rw [← hmul]; field_simp [ha, hqn]
  rw [hsum_eq, norm_div, norm_mul, Real.norm_eq_abs a,
    div_le_iff₀ (mul_pos (abs_pos.mpr ha) (norm_pos_iff.mpr hqn))]
  calc ‖f n - ∑ k ∈ Finset.range (m + 2), c k * q n ^ k‖
      ≤ ε * |a| * ‖q n ^ (m + 1)‖ := hn
    _ = ε * ‖q n ^ m‖ * (|a| * ‖q n‖) := by
        simp only [Real.norm_eq_abs, abs_pow, pow_succ, abs_mul]; ring

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma coeff_pow_eq_zero_of_lt {P : Polynomial ℝ} (hP : P.coeff 0 = 0) {r k : ℕ}
    (hkr : k < r) : (P ^ r).coeff k = 0 :=
  Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hP) r) k hkr

private lemma coeff_pow_eq_of_eq_le {P Q : Polynomial ℝ} {k : ℕ}
    (hPQ : ∀ j ≤ k, P.coeff j = Q.coeff j) (r : ℕ) : (P ^ r).coeff k = (Q ^ r).coeff k := by
  have hdvd : Polynomial.X ^ (k + 1) ∣ P - Q := Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ by
    rw [Polynomial.coeff_sub, hPQ j (by omega), sub_self]
  have hzero := Polynomial.X_pow_dvd_iff.mp
    (hdvd.trans (sub_dvd_pow_sub_pow P Q r)) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at hzero; exact sub_eq_zero.mp hzero

private lemma coeff_pow_self_of_coeff_zero {P : Polynomial ℝ} (hP : P.coeff 0 = 0) (r : ℕ) :
    (P ^ r).coeff r = P.coeff 1 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (r, 1)]
    · rw [ih]
    · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
      rcases lt_trichotomy a r with har | rfl | har
      · rw [coeff_pow_eq_zero_of_lt hP har, zero_mul]
      · exact absurd (show (a, b) = (a, 1) by ext <;> [rfl; omega]) hne
      · rw [show b = 0 by omega, hP, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot

private lemma poly_sum_coeff (c : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ Finset.range (m + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j = c j := by
  rw [coeff_finset_sum]; simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j] <;> simp_all [ne_comm, show j < m + 1 by omega]

/-- Formal composition polynomial $\sum_{r=0}^m \ell_r \left(\sum_{j=0}^m c_j X^j\right)^r$. -/
noncomputable def polyComp (ℓ c : ℕ → ℝ) (m : ℕ) : Polynomial ℝ := ∑ r ∈ Finset.range (m + 1),
    Polynomial.C (ℓ r) * (∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * Polynomial.X ^ j) ^ r

/-- Definitional unfolding of `Papers.arxiv_2607_14792.polyComp`. -/
theorem polyComp_def (ℓ c : ℕ → ℝ) (m : ℕ) :
    polyComp ℓ c m = ∑ r ∈ Finset.range (m + 1), Polynomial.C (ℓ r) *
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * Polynomial.X ^ j) ^ r := by rfl

/-- The $k$-th formal power-series coefficient of the composition
$\sum_{r \ge 0} \ell_r (\sum_{j \ge 1} c_j X^j)^r$. -/
noncomputable def compPolyCoeff (ℓ c : ℕ → ℝ) (k : ℕ) : ℝ := (polyComp ℓ c k).coeff k

/-- Definitional unfolding of `Papers.arxiv_2607_14792.compPolyCoeff`. -/
theorem compPolyCoeff_def (ℓ c : ℕ → ℝ) (k : ℕ) :
    compPolyCoeff ℓ c k = (polyComp ℓ c k).coeff k := by rfl

/-- Constant-term identity for `compPolyCoeff`: the $0$-th coefficient is $\ell_0$. -/
theorem compPolyCoeff_zero (ℓ c : ℕ → ℝ) : compPolyCoeff ℓ c 0 = ℓ 0 := by
  rw [compPolyCoeff_def, polyComp]
  simp [Polynomial.coeff_C]

/-- When $c_0 = 0$, the coefficient of $X^k$ ($k \le m$) in `polyComp ℓ c m` stabilizes at
`compPolyCoeff ℓ c k`. -/
theorem polyComp_coeff_eq {ℓ c : ℕ → ℝ} (hc0 : c 0 = 0) {m k : ℕ} (hkm : k ≤ m) :
    (polyComp ℓ c m).coeff k = compPolyCoeff ℓ c k := by
  let Pm : Polynomial ℝ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * Polynomial.X ^ j
  let Pk : Polynomial ℝ := ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Polynomial.X ^ j
  have hPm0 : Pm.coeff 0 = 0 := (poly_sum_coeff c (Nat.zero_le m)).trans hc0
  have hagree : ∀ j ≤ k, Pm.coeff j = Pk.coeff j := fun j hj ↦ by
    rw [poly_sum_coeff c (hj.trans hkm), poly_sum_coeff c hj]
  rw [compPolyCoeff_def, polyComp, polyComp, coeff_finset_sum, coeff_finset_sum]
  change ∑ r ∈ Finset.range (m + 1), (Polynomial.C (ℓ r) * Pm ^ r).coeff k =
    ∑ r ∈ Finset.range (k + 1), (Polynomial.C (ℓ r) * Pk ^ r).coeff k
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ m + 1)]
  have htail : ∑ r ∈ Finset.Ico (k + 1) (m + 1), (Polynomial.C (ℓ r) * Pm ^ r).coeff k = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_lt hPm0 (Finset.mem_Ico.mp hr).1, mul_zero]
  rw [htail, add_zero]; exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_pow_eq_of_eq_le hagree r]

/-- Composing a $C^m$ function $g$ at $0$ with a sequence $f_n = \sum_{j=1}^m c_j q_n^j + o(q_n^m)$
yields the order-$m$ expansion with coefficients `compPolyCoeff`. -/
theorem comp_polyExpansion {f q : ℕ → ℝ} {m : ℕ} {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hq : Tendsto q atTop (𝓝 0)) (hc0 : c 0 = 0) (hf : HasPolyExpansion f q m c)
    (hg : ContDiffAt ℝ (m : ℕ) g 0) :
    HasPolyExpansion (fun n ↦ g (f n)) q m
      (compPolyCoeff (fun r ↦ iteratedDeriv r g 0 / (r ! : ℝ)) c) := by
  let a : ℕ → ℝ := fun r ↦ iteratedDeriv r g 0 / (r ! : ℝ)
  have hf0 : Tendsto f atTop (𝓝 0) := hf.tendsto_zero hq hc0
  have hfm : (fun n ↦ f n ^ m) =O[atTop] fun n ↦ q n ^ m := by
    cases m with
    | zero => simp [isBigO_refl]
    | succ m' => exact (hf.isBigO_self hq hc0 (by omega)).pow (m' + 1)
  have h_taylor := ((taylor_zero_isLittleO hg).comp_tendsto hf0).trans_isBigO hfm
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * Polynomial.X ^ j
  have hP_eval : ∀ n, P.eval (q n) = ∑ j ∈ Finset.range (m + 1), c j * q n ^ j := fun n ↦ by
    change (Polynomial.evalRingHom (q n)) P = _
    dsimp only [P]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hP0 : Tendsto (fun n ↦ P.eval (q n)) atTop (𝓝 0) := by
    simp_rw [hP_eval, Finset.sum_range_succ', hc0, zero_mul, add_zero]
    simpa [zero_pow (Nat.succ_ne_zero _)] using tendsto_finset_sum (Finset.range m)
      (f := fun j n ↦ c (j + 1) * q n ^ (j + 1)) fun j _ ↦ tendsto_const_nhds.mul (hq.pow (j + 1))
  have h_pow_diff : ∀ r : ℕ, (fun n ↦ f n ^ r - (P ^ r).eval (q n)) =o[atTop]
      fun n ↦ q n ^ m := fun r ↦ by
    have h_factor : ∀ n, f n ^ r - (P ^ r).eval (q n) =
        (∑ i ∈ Finset.range r, f n ^ i * P.eval (q n) ^ (r - 1 - i)) * (f n - P.eval (q n)) :=
      fun n ↦ by rw [Polynomial.eval_pow, geom_sum₂_mul]
    have h_sum_lim := tendsto_finset_sum (Finset.range r) fun i _ ↦
      (hf0.pow i).mul (hP0.pow (r - 1 - i))
    have h_rem : (fun n ↦ f n - P.eval (q n)) =o[atTop] fun n ↦ q n ^ m := by
      rw [hasPolyExpansion_iff] at hf; simpa only [hP_eval] using hf
    exact ((h_sum_lim.isBigO_one ℝ).mul_isLittleO h_rem).congr'
      (Eventually.of_forall fun n ↦ (h_factor n).symm) (Eventually.of_forall fun _ ↦ by simp)
  have h_poly_diff : (fun n ↦ ∑ r ∈ Finset.range (m + 1), a r * f n ^ r -
      (polyComp a c m).eval (q n)) =o[atTop] fun n ↦ q n ^ m := by
    refine (IsLittleO.sum (s := Finset.range (m + 1)) fun r _ ↦
      (h_pow_diff r).const_mul_left (a r)).congr'
      (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]; congr 1
    change _ = (Polynomial.evalRingHom (q n))
      (∑ r ∈ Finset.range (m + 1), Polynomial.C (a r) * P ^ r)
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ by simp
  let N := max (m + 1) ((polyComp a c m).natDegree + 1)
  have h_tail : (fun n ↦ ∑ k ∈ Finset.Ico (m + 1) N, (polyComp a c m).coeff k * q n ^ k)
      =o[atTop] fun n ↦ q n ^ m := (IsLittleO.sum (s := Finset.Ico (m + 1) N) fun k hk ↦
      (isLittleO_pow_atTop hq (Finset.mem_Ico.mp hk).1).const_mul_left
        ((polyComp a c m).coeff k)).congr'
      (Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply])
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((h_taylor.add h_poly_diff).add h_tail).congr'
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; have hev : (polyComp a c m).eval (q n) =
      ∑ k ∈ Finset.range N, (polyComp a c m).coeff k * q n ^ k :=
    Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) (q n)
  have hsplit : ∑ k ∈ Finset.range N, (polyComp a c m).coeff k * q n ^ k =
      ∑ k ∈ Finset.range (m + 1), compPolyCoeff a c k * q n ^ k +
        ∑ k ∈ Finset.Ico (m + 1) N, (polyComp a c m).coeff k * q n ^ k := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left (m + 1) _)]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [polyComp_coeff_eq hc0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  change (g (f n) - ∑ k ∈ Finset.range (m + 1), a k * f n ^ k) +
      (∑ r ∈ Finset.range (m + 1), a r * f n ^ r - (polyComp a c m).eval (q n)) +
      ∑ k ∈ Finset.Ico (m + 1) N, (polyComp a c m).coeff k * q n ^ k =
    g (f n) - ∑ j ∈ Finset.range (m + 1), compPolyCoeff a c j * q n ^ j
  linarith [hev, hsplit]

/-- Perturbation comparison for `compPolyCoeff`. -/
theorem compPolyCoeff_comparison {ℓ ℓ' c c' : ℕ → ℝ} {d : ℕ} {Δ δ : ℝ} (hd : 1 ≤ d)
    (hc0 : c 0 = 0) (hc0' : c' 0 = 0) (hc_lt : ∀ j < d, c' j = c j) (hΔ : c' d - c d = Δ)
    (hℓ_lt : ∀ r < d, ℓ' r = ℓ r) (hδ : ℓ' d - ℓ d = δ) (hedge : d = 1 → δ = 0 ∨ Δ = 0) :
    (∀ k < d, compPolyCoeff ℓ' c' k = compPolyCoeff ℓ c k) ∧
      compPolyCoeff ℓ' c' d - compPolyCoeff ℓ c d = ℓ 1 * Δ + δ * c 1 ^ d := by
  constructor
  · intro k hk; simp only [compPolyCoeff_def, polyComp, coeff_finset_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hsum : (∑ j ∈ Finset.range (k + 1), Polynomial.C (c' j) * Polynomial.X ^ j) =
        ∑ j ∈ Finset.range (k + 1), Polynomial.C (c j) * Polynomial.X ^ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hc_lt j (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk)]
    rw [hℓ_lt r (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hk), hsum]
  · let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j
    let P' : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1), Polynomial.C (c' j) * Polynomial.X ^ j
    have hP0 : P.coeff 0 = 0 := (poly_sum_coeff c (Nat.zero_le d)).trans hc0
    have hP'0 : P'.coeff 0 = 0 := (poly_sum_coeff c' (Nat.zero_le d)).trans hc0'
    have hXdvd : Polynomial.X ^ d ∣ P' - P := Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ by
      rw [Polynomial.coeff_sub, poly_sum_coeff c' (by omega), poly_sum_coeff c (by omega),
        hc_lt j hj, sub_self]
    have hpow_ge2 : ∀ r, 2 ≤ r → (P' ^ r).coeff d = (P ^ r).coeff d := fun r hr ↦ by
      have hsum_dvd : Polynomial.X ∣ ∑ i ∈ Finset.range r, P' ^ i * P ^ (r - 1 - i) :=
        Finset.dvd_sum fun i hi ↦ by
          have hir := Finset.mem_range.mp hi
          rcases eq_or_ne i 0 with rfl | hi0
          · exact dvd_mul_of_dvd_right (dvd_pow (Polynomial.X_dvd_iff.mpr hP0) (by omega)) _
          · exact dvd_mul_of_dvd_left (dvd_pow (Polynomial.X_dvd_iff.mpr hP'0) hi0) _
      have hdvd : Polynomial.X ^ (d + 1) ∣ P' ^ r - P ^ r := by
        rw [← geom_sum₂_mul P' P r, pow_succ']; exact mul_dvd_mul hsum_dvd hXdvd
      have hz := Polynomial.X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
      rw [Polynomial.coeff_sub] at hz; exact sub_eq_zero.mp hz
    rw [compPolyCoeff_def, compPolyCoeff_def, polyComp, polyComp, coeff_finset_sum,
      coeff_finset_sum, ← Finset.sum_sub_distrib]
    change ∑ r ∈ Finset.range (d + 1),
        ((Polynomial.C (ℓ' r) * P' ^ r).coeff d - (Polynomial.C (ℓ r) * P ^ r).coeff d) = _
    rcases eq_or_lt_of_le hd with rfl | hd2
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; dsimp only [P, P']
      simp only [pow_zero, mul_one, Polynomial.coeff_C, pow_one, Polynomial.coeff_C_mul,
        poly_sum_coeff c' le_rfl, poly_sum_coeff c le_rfl, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
      rcases hedge rfl with hδ0 | hΔ0
      · rw [sub_eq_zero.mp (hδ.trans hδ0), hδ0, zero_mul, add_zero, ← mul_sub, hΔ]; ring
      · rw [sub_eq_zero.mp (hΔ.trans hΔ0), hΔ0, mul_zero, zero_add, ← sub_mul, hδ]; ring
    · have hsplit : Finset.range (d + 1) = insert 0 (insert 1 (insert d (Finset.Ico 2 d))) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp)]
      have h0_term : (Polynomial.C (ℓ' 0) * P' ^ 0).coeff d -
          (Polynomial.C (ℓ 0) * P ^ 0).coeff d = 0 := by
        simp [Polynomial.coeff_C, show d ≠ 0 by omega]
      have h1_term : (Polynomial.C (ℓ' 1) * P' ^ 1).coeff d -
          (Polynomial.C (ℓ 1) * P ^ 1).coeff d = ℓ 1 * Δ := by
        dsimp only [P, P']; simp only [pow_one, Polynomial.coeff_C_mul, poly_sum_coeff c' le_rfl,
          poly_sum_coeff c le_rfl, hℓ_lt 1 hd2, ← mul_sub, hΔ]
      have hd_term : (Polynomial.C (ℓ' d) * P' ^ d).coeff d -
          (Polynomial.C (ℓ d) * P ^ d).coeff d = δ * c 1 ^ d := by
        have hP1 : P.coeff 1 = c 1 := poly_sum_coeff c (by omega : 1 ≤ d)
        simp only [Polynomial.coeff_C_mul, hpow_ge2 d (by omega), ← sub_mul, hδ,
          coeff_pow_self_of_coeff_zero hP0 d, hP1]
      have hmid : ∑ r ∈ Finset.Ico 2 d,
          ((Polynomial.C (ℓ' r) * P' ^ r).coeff d - (Polynomial.C (ℓ r) * P ^ r).coeff d) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hr2 := (Finset.mem_Ico.mp hr).1; have hrd := (Finset.mem_Ico.mp hr).2
          simp only [Polynomial.coeff_C_mul, hℓ_lt r hrd, hpow_ge2 r hr2, sub_self]
      rw [h0_term, h1_term, hd_term, hmid]; ring

/-- Recursive polynomial sequence for the saddlepoint equation $b_n = q_n \Phi(b_n)$. -/
noncomputable def saddlePoly (a : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | m + 1 => saddlePoly a m +
      Polynomial.C ((∑ r ∈ Finset.range (m + 1), Polynomial.C (a r) * saddlePoly a m ^ r).coeff m) *
        Polynomial.X ^ (m + 1)

/-- The $k$-th saddlepoint expansion coefficient $c_k$ for $b_n = q_n \Phi(b_n)$ given Taylor
coefficients $a_r = \Phi^{(r)}(0)/r!$. -/
noncomputable def saddleCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ := (saddlePoly a k).coeff k

private lemma saddlePoly_coeff_eq {a : ℕ → ℝ} {m j : ℕ} :
    (saddlePoly a m).coeff j = if j ≤ m then saddleCoeff a j else 0 := by
  induction m generalizing j with
  | zero => simp only [saddlePoly, Polynomial.coeff_zero, Nat.le_zero]; split_ifs with h
            · subst h; simp [saddleCoeff, saddlePoly]
            · rfl
  | succ m ih =>
    rw [saddlePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ih]
    rcases lt_trichotomy j (m + 1) with hj | rfl | hj
    · simp [show j ≤ m by omega, show j ≤ m + 1 by omega, hj.ne]
    · simp only [show ¬ m + 1 ≤ m by omega, le_rfl, ↓reduceIte, zero_add]
      rw [saddleCoeff, saddlePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; simp [ih]
    · simp [show ¬ j ≤ m by omega, show ¬ j ≤ m + 1 by omega, hj.ne']

/-- Base saddlepoint coefficient $c_0 = 0$. -/
theorem saddleCoeff_zero (a : ℕ → ℝ) : saddleCoeff a 0 = 0 := by simp [saddleCoeff, saddlePoly]

private lemma saddlePoly_eq_sum (a : ℕ → ℝ) (m : ℕ) : saddlePoly a m =
      ∑ j ∈ Finset.range (m + 1), Polynomial.C (saddleCoeff a j) * Polynomial.X ^ j := by
  ext j; rw [saddlePoly_coeff_eq, coeff_finset_sum]; simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ m
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j] <;> simp_all [ne_comm, show j < m + 1 by omega]
  · simp only [hj, ↓reduceIte]; exact (Finset.sum_eq_zero fun i hi ↦ by
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show j ≠ i by omega]).symm

/-- Recurrence relation `saddleCoeff a (k + 1) = compPolyCoeff a (saddleCoeff a) k`. -/
theorem saddleCoeff_succ (a : ℕ → ℝ) (k : ℕ) :
    saddleCoeff a (k + 1) = compPolyCoeff a (saddleCoeff a) k := by
  rw [compPolyCoeff_def, polyComp, ← saddlePoly_eq_sum]; nth_rw 1 [saddleCoeff]
  rw [saddlePoly, Polynomial.coeff_add, saddlePoly_coeff_eq, Polynomial.coeff_C_mul_X_pow]; simp

/-- First saddlepoint coefficient $c_1 = a_0$. -/
theorem saddleCoeff_one (a : ℕ → ℝ) : saddleCoeff a 1 = a 0 := by
  rw [saddleCoeff_succ, compPolyCoeff_def, polyComp]; simp [saddleCoeff_zero]

/-- Second saddlepoint coefficient $c_2 = a_1 a_0$. -/
theorem saddleCoeff_two (a : ℕ → ℝ) : saddleCoeff a 2 = a 1 * a 0 := by
  rw [saddleCoeff_succ, compPolyCoeff_def, polyComp]
  simp [Finset.sum_range_succ, saddleCoeff_zero, saddleCoeff_one, Polynomial.coeff_C]

/-- General polynomial bootstrapping theorem for $b_n = q_n \Phi(b_n)$. -/
theorem exists_saddlepoint_polyExpansion {b q : ℕ → ℝ} {Φ : ℝ → ℝ} {m : ℕ}
    (hq : Tendsto q atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, b n = q n * Φ (b n)) (hΦ : ContDiffAt ℝ (m : ℕ) Φ 0) :
    HasPolyExpansion b q m (saddleCoeff fun r ↦ iteratedDeriv r Φ 0 / (r ! : ℝ)) := by
  let a : ℕ → ℝ := fun r ↦ iteratedDeriv r Φ 0 / (r ! : ℝ)
  induction m with
  | zero =>
    rw [hasPolyExpansion_iff]
    refine ((isLittleO_iff_tendsto fun _ h1 ↦ absurd h1 one_ne_zero).mpr ?_).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ by simp)
    simpa [saddleCoeff_zero] using hb
  | succ m ih =>
    have hΦm : ContDiffAt ℝ (m : ℕ) Φ 0 := hΦ.of_le (by exact_mod_cast Nat.le_succ m)
    have hcomp := comp_polyExpansion hq (saddleCoeff_zero a) (ih hΦm) hΦm
    have hmul : HasPolyExpansion (fun n ↦ q n * Φ (b n)) q (m + 1) (saddleCoeff a) := by
      have hrem : (fun n ↦ q n * Φ (b n) - ∑ j ∈ Finset.range (m + 2), saddleCoeff a j * q n ^ j) =
          fun n ↦ q n * (Φ (b n) -
            ∑ k ∈ Finset.range (m + 1), compPolyCoeff a (saddleCoeff a) k * q n ^ k) := by
        ext n; rw [Finset.sum_range_succ' (fun j ↦ saddleCoeff a j * q n ^ j) (m + 1),
          saddleCoeff_zero, zero_mul, add_zero, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [saddleCoeff_succ]; ring
      rw [hasPolyExpansion_iff, hrem]
      refine ((isBigO_refl q atTop).mul_isLittleO hcomp).congr'
        (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [pow_succ'])
    exact hmul.congr_eventuallyEq (heq.mono fun _ h ↦ h.symm)

/-- Comparison of saddlepoint expansion coefficients under order-$(d-1)$ perturbation ($d \ge 2$).
-/
theorem saddlepoint_polyExpansion_comparison {a a' : ℕ → ℝ} {d : ℕ} {δ : ℝ} (hd : 2 ≤ d)
    (hlt : ∀ j < d - 1, a' j = a j) (hδ : a' (d - 1) - a (d - 1) = δ) :
    (∀ j < d, saddleCoeff a' j = saddleCoeff a j) ∧
      saddleCoeff a' d - saddleCoeff a d = δ * a 0 ^ (d - 1) := by
  have hlt_coeff : ∀ j, j < d → saddleCoeff a' j = saddleCoeff a j := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero => simp [saddleCoeff_zero]
      | succ k =>
        rw [saddleCoeff_succ, saddleCoeff_succ]
        simp only [compPolyCoeff_def, polyComp, coeff_finset_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hsum :
            (∑ i ∈ Finset.range (k + 1), Polynomial.C (saddleCoeff a' i) * Polynomial.X ^ i) =
            ∑ i ∈ Finset.range (k + 1), Polynomial.C (saddleCoeff a i) * Polynomial.X ^ i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hj)]
        rw [hlt r (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (by omega)), hsum]
  refine ⟨hlt_coeff, ?_⟩
  have hcmp := compPolyCoeff_comparison (d := d - 1) (by omega)
    (saddleCoeff_zero a) (saddleCoeff_zero a')
    (fun j hj ↦ hlt_coeff j (by omega))
    (sub_eq_zero.mpr (hlt_coeff (d - 1) (by omega)))
    hlt hδ (fun _ ↦ Or.inr rfl)
  nth_rw 1 [show d = (d - 1) + 1 by omega]; nth_rw 2 [show d = (d - 1) + 1 by omega]
  rw [saddleCoeff_succ, saddleCoeff_succ, hcmp.2, mul_zero, zero_add, saddleCoeff_one]

/-- Taylor-derived saddlepoint coefficients for `nonnegInvTilt μ`. -/
noncomputable def nonnegSaddleCoeff (μ : Measure ℕ) : ℕ → ℝ :=
  saddleCoeff fun r ↦ iteratedDeriv r (nonnegInvTilt μ) 0 / (r ! : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2607_14792.nonnegSaddleCoeff`. -/
theorem nonnegSaddleCoeff_def (μ : Measure ℕ) : nonnegSaddleCoeff μ =
    saddleCoeff fun r ↦ iteratedDeriv r (nonnegInvTilt μ) 0 / (r ! : ℝ) := by rfl

/-- Taylor-derived saddlepoint coefficients for `truncInvTilt μ d`. -/
noncomputable def truncSaddleCoeff (μ : Measure ℕ) (d : ℕ) : ℕ → ℝ :=
  saddleCoeff fun r ↦ iteratedDeriv r (truncInvTilt μ d) 0 / (r ! : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2607_14792.truncSaddleCoeff`. -/
theorem truncSaddleCoeff_def (μ : Measure ℕ) (d : ℕ) : truncSaddleCoeff μ d =
    saddleCoeff fun r ↦ iteratedDeriv r (truncInvTilt μ d) 0 / (r ! : ℝ) := by rfl

/-- Explicit second-order saddlepoint coefficient $c_2 = \frac{p(0)}{p(1)}\bigl(1 -
\frac{2p(0)p(2)}{p(1)^2}\bigr)$ in `\eqref{eqb_n}`. -/
theorem nonnegSaddleCoeff_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2}) :
    nonnegSaddleCoeff μ 2 = ((nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1}) *
        (1 - 2 * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {2} /
          ((nonnegStepLaw μ).real {1}) ^ 2) := by
  let p := fun i : ℕ ↦ (nonnegStepLaw μ).real {i}
  have hp1 : p 1 ≠ 0 := (nonnegStepLaw_pos_of_pos h0 h2).ne'
  have hG := analyticOnNhd_nonnegGenFun μ h0 0 (by simp)
  have hdG : deriv (nonnegGenFun μ) 0 = p 1 := by
    simpa [iteratedDeriv_one, p] using iteratedDeriv_nonnegGenFun_zero μ h0 1
  have hd2G : deriv (deriv (nonnegGenFun μ)) 0 = 2 * p 2 := by
    have h2' := iteratedDeriv_nonnegGenFun_zero μ h0 2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2'; simpa [p] using h2'
  have hG0 : nonnegGenFun μ 0 = p 0 := by
    simpa [iteratedDeriv_zero, p] using iteratedDeriv_nonnegGenFun_zero μ h0 0
  have ha1 : deriv (nonnegInvTilt μ) 0 = 1 - 2 * p 0 * p 2 / p 1 ^ 2 := by
    have hderiv := hG.differentiableAt.hasDerivAt.div hG.deriv.differentiableAt.hasDerivAt
      (by rw [hdG]; exact hp1)
    rw [show nonnegInvTilt μ = nonnegGenFun μ / deriv (nonnegGenFun μ) from
      funext (nonnegInvTilt_def μ), hderiv.deriv, hG0, hdG, hd2G]
    field_simp [hp1]
  rw [nonnegSaddleCoeff, saddleCoeff_two]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_zero,
    iteratedDeriv_one, nonnegInvTilt_zero μ h0 h2.ne', ha1, nonnegStepLaw_real_singleton]
  dsimp only [p]; simp only [nonnegStepLaw_real_singleton]
  field_simp [(sub_pos.mpr h0).ne', h2.ne']

/-- Order-$d$ expansions \eqref{eqb_nordred}, \eqref{eqb_ordre_d-1}, and \eqref{eqbdnordred} for
both $b_n$ and $b_{d,n}$, showing agreement below order $d$ and the exact shift at order $d$. -/
theorem exists_nonneg_and_trunc_saddlepoint_polyExpansion (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ.real {0} < 1) (h1 : 0 < μ.real {1}) (h2 : 0 < μ.real {2})
    {d : ℕ} (hd : 2 ≤ d) {b b_d q : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, b n ∈ Set.Ico 0 1) (hbd : ∀ᶠ n in atTop, b_d n ∈ Set.Icc 0 1)
    (heq : ∀ᶠ n in atTop, nonnegTiltRatio μ (b n) = q n)
    (heqd : ∀ᶠ n in atTop, truncTiltRatio μ d (b_d n) = q n) (hq : Tendsto q atTop (𝓝 0)) :
    nonnegSaddleCoeff μ 0 = 0 ∧ truncSaddleCoeff μ d 0 = 0 ∧
      nonnegSaddleCoeff μ 1 = (nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1} ∧
      HasPolyExpansion b q d (nonnegSaddleCoeff μ) ∧
      HasPolyExpansion b_d q d (truncSaddleCoeff μ d) ∧
      (∀ j < d, truncSaddleCoeff μ d j = nonnegSaddleCoeff μ j) ∧
      truncSaddleCoeff μ d d - nonnegSaddleCoeff μ d =
        (d : ℝ) * (nonnegStepLaw μ).real {0} ^ d * (nonnegStepLaw μ).real {d} /
          ((nonnegStepLaw μ).real {1}) ^ (d + 1) := by
  have hb0 := tendsto_of_nonnegTiltRatio_eq μ h0 h1 h2 hb heq hq
  have hbd0 := tendsto_of_truncTiltRatio_eq μ hd h1 h2 hbd heqd hq
  have hc1 : nonnegSaddleCoeff μ 1 = (nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1} := by
    rw [nonnegSaddleCoeff, saddleCoeff_one]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
      nonnegInvTilt_zero μ h0 h2.ne', nonnegStepLaw_real_singleton]
    field_simp [(sub_pos.mpr h0).ne']
  have hcmp := saddlepoint_polyExpansion_comparison (d := d) hd
    (a := fun r ↦ iteratedDeriv r (nonnegInvTilt μ) 0 / (r ! : ℝ))
    (a' := fun r ↦ iteratedDeriv r (truncInvTilt μ d) 0 / (r ! : ℝ))
    (fun j hj ↦ by rw [iteratedDeriv_nonnegInvTilt_eq_truncInvTilt μ h0 h1 h2 hd hj])
    (iteratedDeriv_truncInvTilt_sub_nonnegInvTilt μ h0 h1 h2 hd)
  have hshift : ((d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} /
      ((nonnegStepLaw μ).real {1}) ^ 2) *
      (iteratedDeriv 0 (nonnegInvTilt μ) 0 / ((0)! : ℝ)) ^ (d - 1) =
      (d : ℝ) * (nonnegStepLaw μ).real {0} ^ d * (nonnegStepLaw μ).real {d} /
        ((nonnegStepLaw μ).real {1}) ^ (d + 1) := by
    have ha0 : iteratedDeriv 0 (nonnegInvTilt μ) 0 / ((0)! : ℝ) =
        (nonnegStepLaw μ).real {0} / (nonnegStepLaw μ).real {1} := by
      rw [nonnegSaddleCoeff, saddleCoeff_one] at hc1; exact hc1
    rw [ha0, div_pow, div_mul_div_comm]
    have hnum : (d : ℝ) * (nonnegStepLaw μ).real {0} * (nonnegStepLaw μ).real {d} *
        (nonnegStepLaw μ).real {0} ^ (d - 1) =
        (d : ℝ) * (nonnegStepLaw μ).real {0} ^ d * (nonnegStepLaw μ).real {d} := by
      rw [mul_right_comm _ ((nonnegStepLaw μ).real {d}), mul_assoc (d : ℝ), ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hnum, ← pow_add, show 2 + (d - 1) = d + 1 by omega]
  refine ⟨saddleCoeff_zero _, saddleCoeff_zero _, hc1, exists_saddlepoint_polyExpansion hq hb0
      (hb.and heq |>.mono fun _ h ↦
        eq_mul_nonnegInvTilt_of_nonnegTiltRatio_eq μ h0 h1 h2 h.1.1 h.1.2 h.2)
      (analyticAt_nonnegInvTilt_zero μ h0 h2).contDiffAt, exists_saddlepoint_polyExpansion hq hbd0
      (hbd.and heqd |>.mono fun _ h ↦
        eq_mul_truncInvTilt_of_truncTiltRatio_eq μ hd h1 h2 h.1.1 h.2)
      (analyticAt_truncInvTilt_zero μ hd h1 h2).contDiffAt, hcmp.1, ?_⟩
  rw [nonnegSaddleCoeff, truncSaddleCoeff, hcmp.2, hshift]

end PolynomialBootstrapping

end Papers.arxiv_2607_14792

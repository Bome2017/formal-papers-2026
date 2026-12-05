module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The finitude of the
   fibers of the complementary Bell numbers", arXiv:2608.00575,
   https://arxiv.org/abs/2608.00575. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00575.MotzkinBell
public import Papers.arxiv_2608_00575.TateStrassmann

/-!
# $2$-adic Interpolation and Finitude of the Fibers of the Complementary Bell Numbers

This module completes the formalization of Section 3 of John M. Campbell's paper
*"The finitude of the fibers of the complementary Bell numbers"* (`arXiv:2608.00575`) under standard
Lean axioms:

1. **Step-$6$ and step-$12$ $2$-adic valuation bounds**: from An's divisibility congruence at step
   $6$, we derive $\nu_2(\Delta_6^r f(n)) \ge r$ and expand the operator identity
   $\Delta_{12} = \Delta_6^2 + 2 \Delta_6$ binomially to establish
   $2^{2r} \mid \Delta_{12}^r f(n)$ and $\nu_2(\Delta_{12}^r f(n)) \ge 2r$ for all $n \ge 0$ and
   $r \ge 1$.
2. **$2$-adic Tate-algebra interpolation modulo $12$**: rescaling unit differences of the
   subsequence $m \mapsto f(a + 12 m)$ to $\Delta_{12}^r f(a)$ and combining the $2^{2r}$
   divisibility bound with Legendre's factorial bound yields the Gauss-norm estimate
   $\|\binom{z}{r} \Delta_{12}^r f(a)\|_{\mathrm{G}} \le 2^{-(r + 1)}$, explicit Cauchy bounds for
   the partial sums $S_{a, M}(z) = \sum_{r=0}^M \binom{z}{r} \Delta_{12}^r f(a)$, convergence to
   an interpolating power series $F_a(z) \in \mathbb{Q}_2\langle z \rangle$, and the exact
   interpolation identity $F_a(m) = f(a + 12 m)$ for all $a, m \in \mathbb{N}$.
3. **Nonconstancy of the interpolating series**: for each residue class $0 \le a < 12$, the strict
   separation $|f(a)| \le 2180 < 17731 \le |f(a + 12)|$ implies $F_a(0) \neq F_a(1)$, so $F_a$ is
   not a constant series in $\mathbb{Q}_2\langle z \rangle$.
4. **Finitude of the fibers, uniform fiber bound, and divergence**: for each $c \in \mathbb{Z}$ and
   $0 \le a < 12$, Strassmann's theorem implies that $G_{a, c}(z) = F_a(z) - c$ has finitely many
   zeros in $\mathbb{Z}_2$; pulling back along $\mathbb{N} \hookrightarrow \mathbb{Z}_2$ and taking
   the union over the $12$ residue classes modulo $12$ proves that every fiber
   $\{n \in \mathbb{N} : f(n) = c\}$ is finite. We also prove the post-theorem remarks on uniform
   fiber cardinality boundedness across all $c \in \mathbb{Z}$ and divergence
   $|f(n)| \to \infty$ as $n \to \infty$, together with explicit multi-element fiber witnesses at
   $c = 1$ ($n = 0, 3, 4$) and $c = -9$ ($n = 6, 7$).

## Main declarations

- `Papers.arxiv_2608_00575.le_addValuation_fwdDiff_six_complementaryBell`,
  `Papers.arxiv_2608_00575.fwdDiff_twelve_iter_eq_sum_fwdDiff_six`,
  `Papers.arxiv_2608_00575.two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell`,
  `Papers.arxiv_2608_00575.le_addValuation_fwdDiff_twelve_complementaryBell`: step-$6$ and
  step-$12$ $2$-adic divisibility and valuation bounds for iterated forward differences of $f$.
- `Papers.arxiv_2608_00575.fwdDiff_one_iter_subseq_twelve`,
  `Papers.arxiv_2608_00575.complementaryBell_add_twelve_mul_eq_sum`,
  `Papers.arxiv_2608_00575.interpolatingPartialSum`,
  `Papers.arxiv_2608_00575.norm_interpolatingPartialSum_sub_le`,
  `Papers.arxiv_2608_00575.interpolatingSeries`,
  `Papers.arxiv_2608_00575.interpolatingFun`,
  `Papers.arxiv_2608_00575.evalTateTwo_interpolatingSeries_natCast`,
  `Papers.arxiv_2608_00575.exists_tateSeries_interpolating_complementaryBell`: Mahler--Newton
  construction of $F_a \in \mathbb{Q}_2\langle z \rangle$ and exact interpolation of
  $m \mapsto f(a + 12 m)$.
- `Papers.arxiv_2608_00575.evalTateTwo_interpolatingSeries_zero_ne_one`,
  `Papers.arxiv_2608_00575.interpolatingSeries_sub_constantCoeff_ne_zero`,
  `Papers.arxiv_2608_00575.interpolatingSeries_ne_algebraMap`,
  `Papers.arxiv_2608_00575.exists_evalTateTwo_interpolatingSeries_ne`: nonconstancy of $F_a$ for
  $0 \le a < 12$.
- `Papers.arxiv_2608_00575.shiftedInterpolatingSeries`,
  `Papers.arxiv_2608_00575.shiftedZeroSet`,
  `Papers.arxiv_2608_00575.finite_shiftedZeroSet`,
  `Papers.arxiv_2608_00575.complementaryBell_add_twelve_mul_eq_iff`,
  `Papers.arxiv_2608_00575.finite_complementaryBell_residue_fiber`,
  `Papers.arxiv_2608_00575.complementaryBell_fiber_eq_biUnion`,
  `Papers.arxiv_2608_00575.finite_complementaryBell_fiber`,
  `Papers.arxiv_2608_00575.encard_complementaryBell_fiber_lt_top`: finiteness of every fiber of
  the complementary Bell numbers.
- `Papers.arxiv_2608_00575.exists_uniform_bound_complementaryBell_fiber`,
  `Papers.arxiv_2608_00575.tendsto_abs_complementaryBell_atTop`,
  `Papers.arxiv_2608_00575.tendsto_natAbs_complementaryBell_atTop`,
  `Papers.arxiv_2608_00575.complementaryBell_multi_fiber_witnesses`: uniform fiber cardinality
  bound, divergence $|f(n)| \to \infty$, and multi-point fiber witnesses.

## Source correspondence

Source file: `ComplementaryV197.tex` (`arXiv:2608.00575`):

- Section 1, `\eqref{displaymain}` and Problem 5.7 remarks (lines 96–128):
  `encard_complementaryBell_fiber_lt_top`, `complementaryBell_multi_fiber_witnesses`.
- Section 3 (`\label{secmain}`), `\eqref{nu2Delta6}` and Lemma 2 (`\label{nu2Delta12}`,
  `\eqref{Delta12r}`–`\eqref{divideterms}`, lines 474–503):
  `le_addValuation_fwdDiff_six_complementaryBell`,
  `fwdDiff_twelve_eq_fwdDiff_six_sq_add_two_smul`,
  `fwdDiff_twelve_iter_eq_sum_fwdDiff_six`,
  `fwdDiff_twelve_iter_complementaryBell_eq_sum`,
  `two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell`,
  `le_addValuation_fwdDiff_twelve_complementaryBell`.
- Section 3, Lemma 3 (`\label{lemmaFf}`, `\eqref{Deltaprime}`–`\eqref{binomialf}`, lines 505–650):
  `fwdDiff_one_subseq_twelve_apply`, `fwdDiff_one_iter_subseq_twelve`,
  `fwdDiff_one_iter_complementaryBell_add_twelve_zero`,
  `shiftOp_iter_complementaryBell_add_twelve_zero`,
  `complementaryBell_add_twelve_mul_eq_sum`,
  `le_addValuation_coeff_fwdDiff_twelve_smul_binomTate`,
  `norm_fwdDiff_twelve_smul_binomTate_le`,
  `norm_sum_Ico_fwdDiff_twelve_smul_binomTate_le`,
  `interpolatingPartialSum`, `norm_interpolatingPartialSum_sub_le`,
  `cauchySeq_interpolatingPartialSum`, `interpolatingSeries`, `tendsto_interpolatingPartialSum`,
  `interpolatingFun`, `norm_evalTateTwo_interpolatingPartialSum_sub_le`,
  `tendsto_evalTateTwo_interpolatingPartialSum`, `hasSum_interpolatingFun`,
  `interpolatingFun_natCast_eq_sum`, `evalTateTwo_interpolatingSeries_natCast`,
  `interpolatingFun_natCast`, `exists_tateSeries_interpolating_complementaryBell`,
  `exists_tateSeries_interpolating_complementaryBell_fin`.
- Section 3, Lemma 4 (`\label{lemmainterpolate}`, lines 652–682):
  `abs_evalTateTwo_interpolatingSeries_zero_lt_one`,
  `evalTateTwo_interpolatingSeries_zero_ne_one`,
  `interpolatingSeries_sub_constantCoeff_ne_zero`,
  `interpolatingSeries_ne_algebraMap`, `exists_evalTateTwo_interpolatingSeries_ne`,
  `exists_nonconstant_tateSeries_interpolating_complementaryBell`.
- Section 3, Theorem 1 (`\label{maintheorem}`, `\eqref{defineGac}`–`\eqref{secondfinite}`,
  lines 686–731): `shiftedInterpolatingSeries`, `shiftedInterpolatingSeries_ne_zero`,
  `shiftedZeroSet`, `finite_shiftedZeroSet`, `complementaryBell_add_twelve_mul_eq_iff`,
  `finite_complementaryBell_residue_fiber`, `complementaryBell_fiber_eq_biUnion`,
  `finite_complementaryBell_fiber`, `encard_complementaryBell_fiber_lt_top`.
- Section 3, concluding remarks on uniform fiber boundedness and divergence (lines 733–736):
  `exists_uniform_bound_complementaryBell_fiber`,
  `tendsto_abs_complementaryBell_atTop`, `tendsto_natAbs_complementaryBell_atTop`.
-/

@[expose] public section

namespace Papers.arxiv_2608_00575

/-! ### 1. Step-$6$ and step-$12$ $2$-adic valuation bounds -/

/-- Additive $2$-adic valuation bound $\nu_2(\Delta_6^r f(n)) \ge r$ for all $n \in \mathbb{N}$
and $r \ge 1$. -/
theorem le_addValuation_fwdDiff_six_complementaryBell (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((r : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (((fwdDiff 6)^[r] complementaryBell n : ℤ) : ℚ_[2]) :=
  (two_pow_dvd_int_iff_le_addValuation r _).mp
    (two_pow_dvd_fwdDiff_six_complementaryBell n hr)

/-- Operator decomposition $\Delta_{12} g = \Delta_6^2 g + 2 \Delta_6 g$ on integer sequences
$g : \mathbb{N} \to \mathbb{Z}$. -/
theorem fwdDiff_twelve_eq_fwdDiff_six_sq_add_two_smul (g : ℕ → ℤ) :
    fwdDiff 12 g = (fwdDiff 6)^[2] g + 2 • fwdDiff 6 g := by
  ext n
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Pi.add_apply,
    nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply, fwdDiff_nat_apply]
  rw [Nat.add_assoc]
  ring

/-- Binomial expansion of the iterated step-$12$ forward-difference operator in terms of step-$6$
forward differences:
$\Delta_{12}^r g(n) = \sum_{j=0}^r \binom{r}{j} 2^{r-j} \Delta_6^{r+j} g(n)$. -/
theorem fwdDiff_twelve_iter_eq_sum_fwdDiff_six (g : ℕ → ℤ) (r n : ℕ) :
    (fwdDiff 12)^[r] g n =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℤ) * (2 : ℤ) ^ (r - j) * (fwdDiff 6)^[r + j] g n := by
  let D6 : Module.End ℤ (ℕ → ℤ) := fwdDiff_aux.fwdDiffₗ ℕ ℤ 6
  let D12 : Module.End ℤ (ℕ → ℤ) := fwdDiff_aux.fwdDiffₗ ℕ ℤ 12
  have hD12 : D12 = D6 * (D6 + 2) := by
    rw [mul_add]
    ext f m
    have hstep := congrFun (fwdDiff_twelve_eq_fwdDiff_six_sq_add_two_smul f) m
    have hsq : (D6 * D6) f m = (fwdDiff 6)^[2] f m := by
      rw [← sq, ← fwdDiff_aux.coe_fwdDiffₗ_pow 6 2]
    have hlin : (D6 * 2) f m = 2 * fwdDiff 6 f m := by
      have hc : D6 * 2 = 2 * D6 := (Commute.ofNat_right D6 2).eq
      rw [hc]
      rfl
    change fwdDiff 12 f m = (D6 * D6 + D6 * 2) f m
    rw [LinearMap.add_apply, Pi.add_apply, hsq, hlin, hstep, Pi.add_apply, nsmul_eq_mul,
      Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have hcomm_fac : Commute D6 (D6 + 2) :=
    (Commute.refl D6).add_right (Commute.ofNat_right D6 2)
  have hpow : D12 ^ r =
      ∑ j ∈ Finset.range (r + 1),
        D6 ^ r * (D6 ^ j * (2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j) * (r.choose j)) := by
    rw [hD12, hcomm_fac.mul_pow, (Commute.ofNat_right D6 2).add_pow, Finset.mul_sum]
  have happ := congrFun (congrArg (fun T : Module.End ℤ (ℕ → ℤ) ↦ T g) hpow) n
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow 12 r]
  change (D12 ^ r) g n = _
  rw [happ, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : D6 ^ r * (D6 ^ j * (2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j) * (r.choose j)) =
      ((r.choose j : ℤ) * (2 : ℤ) ^ (r - j)) • D6 ^ (r + j) := by
    have hcr : Commute (D6 ^ r * D6 ^ j)
        ((2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j) * (r.choose j)) :=
      ((Commute.ofNat_right (D6 ^ r * D6 ^ j) 2).pow_right (r - j)).mul_right
        (Nat.cast_commute (r.choose j) (D6 ^ r * D6 ^ j)).symm
    calc
      D6 ^ r * (D6 ^ j * (2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j) * (r.choose j))
          = (D6 ^ r * D6 ^ j) * ((2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j) * (r.choose j)) := by
            rw [mul_assoc (D6 ^ j), ← mul_assoc (D6 ^ r)]
      _ = ((2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j) * (r.choose j)) * (D6 ^ r * D6 ^ j) :=
            hcr.eq
      _ = ((r.choose j : Module.End ℤ (ℕ → ℤ)) * (2 : Module.End ℤ (ℕ → ℤ)) ^ (r - j)) *
            D6 ^ (r + j) := by
            rw [pow_add, ((Commute.ofNat_left 2 (r.choose j : Module.End ℤ (ℕ → ℤ))).pow_left
              (r - j)).eq]
      _ = (((r.choose j : ℤ) * (2 : ℤ) ^ (r - j) : ℤ) : Module.End ℤ (ℕ → ℤ)) *
            D6 ^ (r + j) := by
            push_cast
            rfl
      _ = ((r.choose j : ℤ) * (2 : ℤ) ^ (r - j)) • D6 ^ (r + j) := by
            ext f m
            simp [mul_apply_eq_comp]
  rw [hterm, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  change (r.choose j : ℤ) * (2 : ℤ) ^ (r - j) *
      ((fwdDiff_aux.fwdDiffₗ ℕ ℤ 6 ^ (r + j)) g n) = _
  rw [fwdDiff_aux.coe_fwdDiffₗ_pow]

/-- Specialization of the step-$12$ binomial operator expansion to the complementary Bell numbers:
$\Delta_{12}^r f(n) = \sum_{j=0}^r \binom{r}{j} 2^{r-j} \Delta_6^{r+j} f(n)$. -/
theorem fwdDiff_twelve_iter_complementaryBell_eq_sum (r n : ℕ) :
    (fwdDiff 12)^[r] complementaryBell n =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℤ) * (2 : ℤ) ^ (r - j) * (fwdDiff 6)^[r + j] complementaryBell n :=
  fwdDiff_twelve_iter_eq_sum_fwdDiff_six complementaryBell r n

/-- For all $n \in \mathbb{N}$ and $r \ge 1$, $2^{2r}$ divides $\Delta_{12}^r f(n)$ in
$\mathbb{Z}$. -/
theorem two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℤ) ^ (2 * r) ∣ (fwdDiff 12)^[r] complementaryBell n := by
  rw [fwdDiff_twelve_iter_complementaryBell_eq_sum]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrj : 1 ≤ r + j := by omega
  have hdvd6 : (2 : ℤ) ^ (r + j) ∣ (fwdDiff 6)^[r + j] complementaryBell n :=
    two_pow_dvd_fwdDiff_six_complementaryBell n hrj
  have hpow : (2 : ℤ) ^ (2 * r) = (2 : ℤ) ^ (r - j) * (2 : ℤ) ^ (r + j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_assoc, hpow]
  exact dvd_mul_of_dvd_right (mul_dvd_mul_left ((2 : ℤ) ^ (r - j)) hdvd6) (r.choose j : ℤ)

/-- Additive $2$-adic valuation bound $\nu_2(\Delta_{12}^r f(n)) \ge 2r$ for all $n \in \mathbb{N}$
and $r \ge 1$. -/
theorem le_addValuation_fwdDiff_twelve_complementaryBell (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r : ℤ) : WithTop ℤ) ≤
      Padic.addValuation (((fwdDiff 12)^[r] complementaryBell n : ℤ) : ℚ_[2]) := by
  have hdvd := (two_pow_dvd_int_iff_le_addValuation (2 * r) _).mp
    (two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell n hr)
  simpa using hdvd

/-! ### 2. $2$-adic Tate-algebra interpolation modulo $12$ -/

/-- Unit forward difference of the stride-$12$ subsequence $j \mapsto g(a + 12 j)$:
$\Delta_1 (j \mapsto g(a + 12 j))(m) = g(a + 12(m + 1)) - g(a + 12 m)$. -/
theorem fwdDiff_one_subseq_twelve_apply (g : ℕ → ℤ) (a m : ℕ) :
    fwdDiff 1 (fun j ↦ g (a + 12 * j)) m = g (a + 12 * (m + 1)) - g (a + 12 * m) :=
  rfl

/-- Iterated unit forward differences of the stride-$12$ subsequence $j \mapsto g(a + 12 j)$ agree
with iterated step-$12$ forward differences of $g$ evaluated at $a + 12 m$. -/
theorem fwdDiff_one_iter_subseq_twelve (g : ℕ → ℤ) (a r m : ℕ) :
    (fwdDiff 1)^[r] (fun j ↦ g (a + 12 * j)) m = (fwdDiff 12)^[r] g (a + 12 * m) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff_nat_apply,
      fwdDiff_nat_apply, ih (m + 1), ih m, show a + 12 * (m + 1) = a + 12 * m + 12 by omega]

/-- Evaluating the $r$-th unit forward difference of $m \mapsto f(a + 12 m)$ at $m = 0$ yields
$\Delta_{12}^r f(a)$. -/
@[simp]
theorem fwdDiff_one_iter_complementaryBell_add_twelve_zero (a r : ℕ) :
    (fwdDiff 1)^[r] (fun m ↦ complementaryBell (a + 12 * m)) 0 =
      (fwdDiff 12)^[r] complementaryBell a := by
  simpa using fwdDiff_one_iter_subseq_twelve complementaryBell a r 0

/-- Iterated forward-shift expansion of $j \mapsto f(a + 12 j)$ at $j = 0$ in terms of unit forward
differences:
$(\mathcal{S}^m (j \mapsto f(a + 12 j)))(0) =
\sum_{r=0}^m \binom{m}{r} (\Delta_1^r (j \mapsto f(a + 12 j)))(0)$. -/
theorem shiftOp_iter_complementaryBell_add_twelve_zero (a m : ℕ) :
    (shiftOp^[m] (fun j ↦ complementaryBell (a + 12 * j))) 0 =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℤ) * (fwdDiff 1)^[r] (fun j ↦ complementaryBell (a + 12 * j)) 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun j ↦ complementaryBell (a + 12 * j)) m 0
  rw [shiftOp_iterate_apply, zero_add]
  simp only [zero_add, smul_eq_mul, mul_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [nsmul_eq_mul]

/-- Discrete Newton expansion $f(a + 12 m) = \sum_{r=0}^m \binom{m}{r} \Delta_{12}^r f(a)$ for all
$a, m \in \mathbb{N}$. -/
theorem complementaryBell_add_twelve_mul_eq_sum (a m : ℕ) :
    complementaryBell (a + 12 * m) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℤ) * (fwdDiff 12)^[r] complementaryBell a := by
  have h := shiftOp_iter_complementaryBell_add_twelve_zero a m
  rw [shiftOp_iterate_apply, zero_add] at h
  rw [h]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [fwdDiff_one_iter_complementaryBell_add_twelve_zero]

/-- Coefficientwise additive $2$-adic valuation bound: for all $a \in \mathbb{N}$, $r \ge 1$, and
$j \in \mathbb{N}$, every coefficient of $\binom{z}{r} \Delta_{12}^r f(a)$ in
$\mathbb{Q}_2\langle z \rangle$ has $2$-adic valuation at least $r + 1$. -/
theorem le_addValuation_coeff_fwdDiff_twelve_smul_binomTate (a : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (j : ℕ) :
    ((r + 1 : ℤ) : WithTop ℤ) ≤
      Padic.addValuation
        ((((((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) •
          binomTate r : TateAlgebraTwo) : PowerSeries ℚ_[2]).coeff j) :=
  le_addValuation_coeff_intCast_smul_binomTate hr
    (two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell a hr) j

/-- Gauss-norm bound $\|\binom{z}{r} \Delta_{12}^r f(a)\|_{\mathrm{G}} \le 2^{-(r + 1)}$ in
$\mathbb{Q}_2\langle z \rangle$ for all $a \in \mathbb{N}$ and $r \ge 1$. -/
theorem norm_fwdDiff_twelve_smul_binomTate_le (a : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ‖(((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r‖ ≤
      (2 : ℝ) ^ (-(r + 1 : ℤ)) :=
  norm_intCast_smul_binomTate_le hr
    (two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell a hr)

private lemma norm_sum_tateAlgebraTwo_le_of_le {ι : Type*} (s : Finset ι)
    (f : ι → TateAlgebraTwo) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_le_max_tateAlgebraTwo _ _).trans
      (max_le (hf i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Ultrametric Gauss-norm tail estimate
$\|\sum_{r = N + 1}^M \binom{z}{r} \Delta_{12}^r f(a)\|_{\mathrm{G}} \le 2^{-(N + 2)}$ in
$\mathbb{Q}_2\langle z \rangle$. -/
theorem norm_sum_Ico_fwdDiff_twelve_smul_binomTate_le (a N M : ℕ) :
    ‖∑ r ∈ Finset.Ico (N + 1) (M + 1),
        (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r‖ ≤
      (2 : ℝ) ^ (-(N + 2 : ℤ)) := by
  refine norm_sum_tateAlgebraTwo_le_of_le _ _ (by positivity) fun r hr ↦ ?_
  have hrN : N + 1 ≤ r := (Finset.mem_Ico.mp hr).1
  exact (norm_fwdDiff_twelve_smul_binomTate_le a (by omega)).trans
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))

/-- The $M$-th Mahler--Newton partial sum
$S_{a, M}(z) = \sum_{r=0}^M \binom{z}{r} \Delta_{12}^r f(a) \in \mathbb{Q}_2\langle z \rangle$. -/
noncomputable def interpolatingPartialSum (a M : ℕ) : TateAlgebraTwo :=
  ∑ r ∈ Finset.range (M + 1),
    (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r

/-- Definitional unfolding of `interpolatingPartialSum`. -/
theorem interpolatingPartialSum_def (a M : ℕ) :
    interpolatingPartialSum a M =
      ∑ r ∈ Finset.range (M + 1),
        (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r :=
  rfl

/-- Difference of partial sums $S_{a, M} - S_{a, N}$ as a sum over $N + 1 \le r \le M$ whenever
$N \le M$. -/
theorem interpolatingPartialSum_sub_eq_sum_Ico (a : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    interpolatingPartialSum a M - interpolatingPartialSum a N =
      ∑ r ∈ Finset.Ico (N + 1) (M + 1),
        (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r := by
  refine Nat.le_induction ?_ ?_ M hNM
  · simp [interpolatingPartialSum_def]
  · intro k hk ih
    have hk' : N + 1 ≤ k + 1 := Nat.succ_le_succ hk
    rw [interpolatingPartialSum_def a (k + 1), Finset.sum_range_succ, ← interpolatingPartialSum_def,
      add_sub_right_comm, ih, Finset.sum_Ico_succ_top hk']

/-- Quantitative Cauchy estimate $\|S_{a, M} - S_{a, N}\|_{\mathrm{G}} \le 2^{-(N + 2)}$ in
$\mathbb{Q}_2\langle z \rangle$ whenever $N \le M$. -/
theorem norm_interpolatingPartialSum_sub_le (a : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    ‖interpolatingPartialSum a M - interpolatingPartialSum a N‖ ≤ (2 : ℝ) ^ (-(N + 2 : ℤ)) := by
  rw [interpolatingPartialSum_sub_eq_sum_Ico a hNM]
  exact norm_sum_Ico_fwdDiff_twelve_smul_binomTate_le a N M

/-- Gauss-norm summability of the Mahler--Newton series
$\sum_{r=0}^\infty \binom{z}{r} \Delta_{12}^r f(a)$ in $\mathbb{Q}_2\langle z \rangle$. -/
theorem summable_fwdDiff_twelve_smul_binomTate (a : ℕ) :
    Summable (fun r ↦ (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r) :=
  summable_intCast_smul_binomTate fun _ hr ↦
    two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell a hr

/-- The $2$-adic interpolating series
$F_a(z) = \sum_{r=0}^\infty \binom{z}{r} \Delta_{12}^r f(a) \in \mathbb{Q}_2\langle z \rangle$
associated with residue parameter $a \in \mathbb{N}$. -/
noncomputable def interpolatingSeries (a : ℕ) : TateAlgebraTwo :=
  ∑' r : ℕ, (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r

/-- Definitional unfolding of `interpolatingSeries`. -/
theorem interpolatingSeries_def (a : ℕ) :
    interpolatingSeries a =
      ∑' r : ℕ, (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r :=
  rfl

/-- Unconditional Gauss-norm summation of $\binom{z}{r} \Delta_{12}^r f(a)$ to
`interpolatingSeries a` in $\mathbb{Q}_2\langle z \rangle$. -/
theorem hasSum_interpolatingSeries (a : ℕ) :
    HasSum (fun r ↦ (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) • binomTate r)
      (interpolatingSeries a) := by
  rw [interpolatingSeries_def]
  exact (summable_fwdDiff_twelve_smul_binomTate a).hasSum

/-- The partial sums $S_{a, M}$ converge to $F_a$ in $\mathbb{Q}_2\langle z \rangle$ with respect
to the Gauss norm as $M \to \infty$. -/
theorem tendsto_interpolatingPartialSum (a : ℕ) :
    Filter.Tendsto (interpolatingPartialSum a) Filter.atTop (nhds (interpolatingSeries a)) :=
  (hasSum_interpolatingSeries a).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- The sequence $(S_{a, M})_{M \ge 0}$ of partial sums is Cauchy in
$\mathbb{Q}_2\langle z \rangle$ with respect to the Gauss norm. -/
theorem cauchySeq_interpolatingPartialSum (a : ℕ) :
    CauchySeq (interpolatingPartialSum a) :=
  (tendsto_interpolatingPartialSum a).cauchySeq

/-- The $2$-adic analytic function $\mathcal{F}_a : \mathbb{Z}_2 \to \mathbb{Q}_2$ induced by
evaluating $F_a \in \mathbb{Q}_2\langle z \rangle$ on $\mathbb{Z}_2$. -/
noncomputable def interpolatingFun (a : ℕ) (y : ℤ_[2]) : ℚ_[2] :=
  evalTateTwo (interpolatingSeries a) y

/-- Definitional unfolding of `interpolatingFun`. -/
theorem interpolatingFun_def (a : ℕ) (y : ℤ_[2]) :
    interpolatingFun a y = evalTateTwo (interpolatingSeries a) y :=
  rfl

/-- Uniform evaluation error bound
$|S_{a, N}(y) - \mathcal{F}_a(y)|_2 \le \|S_{a, N} - F_a\|_{\mathrm{G}}$ for all
$y \in \mathbb{Z}_2$. -/
theorem norm_evalTateTwo_interpolatingPartialSum_sub_le (a N : ℕ) (y : ℤ_[2]) :
    ‖evalTateTwo (interpolatingPartialSum a N) y - interpolatingFun a y‖ ≤
      ‖interpolatingPartialSum a N - interpolatingSeries a‖ := by
  rw [interpolatingFun_def]
  exact norm_evalTateTwo_sub_le (interpolatingPartialSum a N) (interpolatingSeries a) y

/-- Pointwise $2$-adic convergence $\lim_{N \to \infty} S_{a, N}(y) = \mathcal{F}_a(y)$ in
$\mathbb{Q}_2$ for every $y \in \mathbb{Z}_2$. -/
theorem tendsto_evalTateTwo_interpolatingPartialSum (a : ℕ) (y : ℤ_[2]) :
    Filter.Tendsto (fun N ↦ evalTateTwo (interpolatingPartialSum a N) y) Filter.atTop
      (nhds (interpolatingFun a y)) := by
  rw [interpolatingFun_def]
  exact ((continuous_evalTateTwo_left y).tendsto (interpolatingSeries a)).comp
    (tendsto_interpolatingPartialSum a)

/-- Mahler series expansion
$\mathcal{F}_a(y) = \sum_{r=0}^\infty \binom{y}{r} \Delta_{12}^r f(a)$ in $\mathbb{Q}_2$ for every
$y \in \mathbb{Z}_2$. -/
theorem hasSum_interpolatingFun (a : ℕ) (y : ℤ_[2]) :
    HasSum
      (fun r ↦ (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) *
        ((Ring.choose y r : ℤ_[2]) : ℚ_[2]))
      (interpolatingFun a y) := by
  rw [interpolatingFun_def, interpolatingSeries_def]
  exact hasSum_evalTateTwo_tsum_intCast_smul_binomTate
    (fun _ hr ↦ two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell a hr) y

/-- Finite sum evaluation
$\mathcal{F}_a(m) = \sum_{r=0}^m \binom{m}{r} \Delta_{12}^r f(a)$ at every nonnegative integer
$m \in \mathbb{N} \subseteq \mathbb{Z}_2$. -/
theorem interpolatingFun_natCast_eq_sum (a m : ℕ) :
    interpolatingFun a (m : ℤ_[2]) =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℚ_[2]) * (((fwdDiff 12)^[r] complementaryBell a : ℤ) : ℚ_[2]) := by
  rw [interpolatingFun_def, interpolatingSeries_def,
    evalTateTwo_tsum_intCast_smul_binomTate_natCast
      (fun _ hr ↦ two_pow_two_mul_dvd_fwdDiff_twelve_complementaryBell a hr) m]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact $2$-adic interpolation identity $F_a(m) = f(a + 12 m)$ in $\mathbb{Q}_2$ for all
$a, m \in \mathbb{N}$. -/
@[simp, grind =]
theorem evalTateTwo_interpolatingSeries_natCast (a m : ℕ) :
    evalTateTwo (interpolatingSeries a) (m : ℤ_[2]) =
      (complementaryBell (a + 12 * m) : ℚ_[2]) := by
  rw [← interpolatingFun_def, interpolatingFun_natCast_eq_sum,
    complementaryBell_add_twelve_mul_eq_sum]
  push_cast
  rfl

/-- Exact interpolation identity $\mathcal{F}_a(m) = f(a + 12 m)$ for `interpolatingFun` at all
$a, m \in \mathbb{N}$. -/
@[simp, grind =]
theorem interpolatingFun_natCast (a m : ℕ) :
    interpolatingFun a (m : ℤ_[2]) = (complementaryBell (a + 12 * m) : ℚ_[2]) := by
  rw [interpolatingFun_def, evalTateTwo_interpolatingSeries_natCast]

/-- Constant term of $F_a \in \mathbb{Q}_2\langle z \rangle$:
`constantCoeff (F_a) = f(a)`. -/
@[simp, grind =]
theorem constantCoeff_interpolatingSeries (a : ℕ) :
    (interpolatingSeries a : PowerSeries ℚ_[2]).constantCoeff = (complementaryBell a : ℚ_[2]) := by
  rw [← evalTateTwo_at_zero]
  simpa using evalTateTwo_interpolatingSeries_natCast a 0

/-- For every nonnegative integer $a \in \mathbb{N}$, there exists a restricted power series
$F \in \mathbb{Q}_2\langle z \rangle$ satisfying $F(m) = f(a + 12 m)$ for all $m \in \mathbb{N}$
(valid for all $a \in \mathbb{N}$, generalizing $a \in \{0, \ldots, 11\}$). -/
theorem exists_tateSeries_interpolating_complementaryBell (a : ℕ) :
    ∃ F : TateAlgebraTwo, ∀ m : ℕ,
      evalTateTwo F (m : ℤ_[2]) = (complementaryBell (a + 12 * m) : ℚ_[2]) :=
  ⟨interpolatingSeries a, evalTateTwo_interpolatingSeries_natCast a⟩

/-- Residue-class formulation on `Fin 12`: for each $a \in \{0, 1, \ldots, 11\}$, there exists a
restricted power series $F \in \mathbb{Q}_2\langle z \rangle$ satisfying $F(m) = f(a + 12 m)$ for
all $m \in \mathbb{N}$. -/
theorem exists_tateSeries_interpolating_complementaryBell_fin (a : Fin 12) :
    ∃ F : TateAlgebraTwo, ∀ m : ℕ,
      evalTateTwo F (m : ℤ_[2]) = (complementaryBell (a.1 + 12 * m) : ℚ_[2]) :=
  exists_tateSeries_interpolating_complementaryBell a.1

/-! ### 3. Nonconstancy of the interpolating series $F_a$ -/

/-- Evaluation of $F_a$ at $0$ and $1$ recovers $f(a)$ and $f(a + 12)$ with strict archimedean
magnitude separation $|f(a)| < |f(a + 12)|$ for every $0 \le a < 12$. -/
theorem abs_evalTateTwo_interpolatingSeries_zero_lt_one {a : ℕ} (ha : a < 12) :
    evalTateTwo (interpolatingSeries a) 0 = (complementaryBell a : ℚ_[2]) ∧
      evalTateTwo (interpolatingSeries a) 1 = (complementaryBell (a + 12) : ℚ_[2]) ∧
      |complementaryBell a| < |complementaryBell (a + 12)| := by
  refine ⟨by simp,
    by simpa using evalTateTwo_interpolatingSeries_natCast a 1,
    abs_complementaryBell_lt_add_twelve ha⟩

/-- For every residue $0 \le a < 12$, the interpolating series $F_a$ takes distinct values at
$0 \in \mathbb{Z}_2$ and $1 \in \mathbb{Z}_2$: $F_a(0) \neq F_a(1)$. -/
theorem evalTateTwo_interpolatingSeries_zero_ne_one {a : ℕ} (ha : a < 12) :
    evalTateTwo (interpolatingSeries a) 0 ≠ evalTateTwo (interpolatingSeries a) 1 := by
  obtain ⟨h0, h1, _⟩ := abs_evalTateTwo_interpolatingSeries_zero_lt_one ha
  rw [h0, h1]
  exact fun h ↦ complementaryBell_ne_add_twelve ha (Int.cast_injective h)

/-- Subtracting the constant coefficient from $F_a$ yields a nonzero element of
$\mathbb{Q}_2\langle z \rangle$ whenever $0 \le a < 12$. -/
theorem interpolatingSeries_sub_constantCoeff_ne_zero {a : ℕ} (ha : a < 12) :
    interpolatingSeries a -
        algebraMap ℚ_[2] TateAlgebraTwo
          ((interpolatingSeries a : PowerSeries ℚ_[2]).constantCoeff) ≠ 0 :=
  sub_constantCoeff_ne_zero_of_evalTateTwo_ne (evalTateTwo_interpolatingSeries_zero_ne_one ha)

/-- For every $0 \le a < 12$ and every scalar $c \in \mathbb{Q}_2$, the interpolating series $F_a$
is distinct from the constant power series $c \in \mathbb{Q}_2\langle z \rangle$. -/
theorem interpolatingSeries_ne_algebraMap {a : ℕ} (ha : a < 12) (c : ℚ_[2]) :
    interpolatingSeries a ≠ algebraMap ℚ_[2] TateAlgebraTwo c := fun h ↦
  sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero
    (interpolatingSeries_sub_constantCoeff_ne_zero ha) c (sub_eq_zero.mpr h)

/-- Function-level nonconstancy on $\mathbb{Z}_2$: for every $0 \le a < 12$, there exist
$y_1, y_2 \in \mathbb{Z}_2$ such that $F_a(y_1) \neq F_a(y_2)$. -/
theorem exists_evalTateTwo_interpolatingSeries_ne {a : ℕ} (ha : a < 12) :
    ∃ y₁ y₂ : ℤ_[2],
      evalTateTwo (interpolatingSeries a) y₁ ≠ evalTateTwo (interpolatingSeries a) y₂ :=
  ⟨0, 1, evalTateTwo_interpolatingSeries_zero_ne_one ha⟩

/-- Combined existence and nonconstancy for $0 \le a < 12$: there exists a nonconstant restricted
power series $F \in \mathbb{Q}_2\langle z \rangle$ interpolating $m \mapsto f(a + 12 m)$ for all
$m \in \mathbb{N}$. -/
theorem exists_nonconstant_tateSeries_interpolating_complementaryBell {a : ℕ} (ha : a < 12) :
    ∃ F : TateAlgebraTwo,
      (∀ c : ℚ_[2], F ≠ algebraMap ℚ_[2] TateAlgebraTwo c) ∧
        ∀ m : ℕ, evalTateTwo F (m : ℤ_[2]) = (complementaryBell (a + 12 * m) : ℚ_[2]) :=
  ⟨interpolatingSeries a, interpolatingSeries_ne_algebraMap ha,
    evalTateTwo_interpolatingSeries_natCast a⟩

/-! ### 4. Finitude of the fibers of the complementary Bell numbers -/

/-- The shifted $2$-adic analytic series
$G_{a, c}(z) = F_a(z) - c \in \mathbb{Q}_2\langle z \rangle$ for $a \in \mathbb{N}$ and
$c \in \mathbb{Z}$. -/
noncomputable def shiftedInterpolatingSeries (a : ℕ) (c : ℤ) : TateAlgebraTwo :=
  interpolatingSeries a - algebraMap ℚ_[2] TateAlgebraTwo (c : ℚ_[2])

/-- Definitional unfolding of `shiftedInterpolatingSeries`. -/
theorem shiftedInterpolatingSeries_def (a : ℕ) (c : ℤ) :
    shiftedInterpolatingSeries a c =
      interpolatingSeries a - algebraMap ℚ_[2] TateAlgebraTwo (c : ℚ_[2]) :=
  rfl

/-- Evaluating $G_{a, c}$ at $y \in \mathbb{Z}_2$ gives $F_a(y) - c$. -/
@[simp, grind =]
theorem evalTateTwo_shiftedInterpolatingSeries (a : ℕ) (c : ℤ) (y : ℤ_[2]) :
    evalTateTwo (shiftedInterpolatingSeries a c) y =
      evalTateTwo (interpolatingSeries a) y - (c : ℚ_[2]) := by
  rw [shiftedInterpolatingSeries_def, evalTateTwo_sub, evalTateTwo_algebraMap]

/-- For every $0 \le a < 12$ and $c \in \mathbb{Z}$, the shifted series $G_{a, c}$ is nonzero in
$\mathbb{Q}_2\langle z \rangle$. -/
theorem shiftedInterpolatingSeries_ne_zero {a : ℕ} (ha : a < 12) (c : ℤ) :
    shiftedInterpolatingSeries a c ≠ 0 := by
  rw [shiftedInterpolatingSeries_def]
  exact sub_algebraMap_ne_zero_of_sub_constantCoeff_ne_zero
    (interpolatingSeries_sub_constantCoeff_ne_zero ha) (c : ℚ_[2])

/-- The $2$-adic zero locus
$Z_{a, c} = \{z \in \mathbb{Z}_2 : G_{a, c}(z) = 0\} \subseteq \mathbb{Z}_2$. -/
def shiftedZeroSet (a : ℕ) (c : ℤ) : Set ℤ_[2] :=
  {z : ℤ_[2] | evalTateTwo (shiftedInterpolatingSeries a c) z = 0}

/-- Definitional unfolding of `shiftedZeroSet`. -/
theorem shiftedZeroSet_def (a : ℕ) (c : ℤ) :
    shiftedZeroSet a c = {z : ℤ_[2] | evalTateTwo (shiftedInterpolatingSeries a c) z = 0} :=
  rfl

/-- Membership characterization for `shiftedZeroSet`. -/
@[simp, grind =]
theorem mem_shiftedZeroSet_iff (a : ℕ) (c : ℤ) (z : ℤ_[2]) :
    z ∈ shiftedZeroSet a c ↔ evalTateTwo (shiftedInterpolatingSeries a c) z = 0 :=
  Iff.rfl

/-- By Strassmann's theorem, the $2$-adic zero locus $Z_{a, c} \subseteq \mathbb{Z}_2$ is finite for
every $0 \le a < 12$ and $c \in \mathbb{Z}$. -/
theorem finite_shiftedZeroSet {a : ℕ} (ha : a < 12) (c : ℤ) :
    (shiftedZeroSet a c).Finite := by
  rw [shiftedZeroSet_def]
  exact finite_zeros_of_ne_zero (shiftedInterpolatingSeries_ne_zero ha c)

/-- For all $a, m \in \mathbb{N}$ and $c \in \mathbb{Z}$, $f(a + 12 m) = c$ holds in $\mathbb{Z}$
if and only if $(m : \mathbb{Z}_2) \in Z_{a, c}$. -/
theorem complementaryBell_add_twelve_mul_eq_iff (a m : ℕ) (c : ℤ) :
    complementaryBell (a + 12 * m) = c ↔ (m : ℤ_[2]) ∈ shiftedZeroSet a c := by
  rw [mem_shiftedZeroSet_iff, evalTateTwo_shiftedInterpolatingSeries,
    evalTateTwo_interpolatingSeries_natCast, sub_eq_zero, Int.cast_inj]

private lemma natCast_padicIntTwo_injective : Function.Injective ((↑) : ℕ → ℤ_[2]) := by
  intro m₁ m₂ h
  exact Nat.cast_injective (R := ℚ_[2]) (by simpa using congrArg ((↑) : ℤ_[2] → ℚ_[2]) h)

/-- For every residue $0 \le a < 12$ and integer $c \in \mathbb{Z}$, the residue-class fiber
$\{m \in \mathbb{N} : f(a + 12 m) = c\}$ is finite. -/
theorem finite_complementaryBell_residue_fiber {a : ℕ} (ha : a < 12) (c : ℤ) :
    {m : ℕ | complementaryBell (a + 12 * m) = c}.Finite := by
  have hpre : {m : ℕ | complementaryBell (a + 12 * m) = c} =
      ((↑) : ℕ → ℤ_[2]) ⁻¹' shiftedZeroSet a c := by
    ext m
    simp [complementaryBell_add_twelve_mul_eq_iff]
  rw [hpre]
  exact (finite_shiftedZeroSet ha c).preimage natCast_padicIntTwo_injective.injOn

/-- Decomposition of the fiber $\{n \in \mathbb{N} : f(n) = c\}$ into the union of the $12$
residue classes modulo $12$. -/
theorem complementaryBell_fiber_eq_biUnion (c : ℤ) :
    {n : ℕ | complementaryBell n = c} =
      ⋃ a ∈ Finset.range 12,
        (fun m ↦ a + 12 * m) '' {m : ℕ | complementaryBell (a + 12 * m) = c} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_image]
  constructor
  · intro hn
    have hdiv : n % 12 + 12 * (n / 12) = n := by omega
    exact ⟨n % 12, Nat.mod_lt n (by decide), n / 12, hdiv.symm ▸ hn, hdiv⟩
  · rintro ⟨a, _, m, hm, rfl⟩
    exact hm

/-- **Finitude of the fibers of the complementary Bell numbers**: for every integer
$c \in \mathbb{Z}$, the fiber $\{n \in \mathbb{N} : f(n) = c\}$ is finite. -/
theorem finite_complementaryBell_fiber (c : ℤ) :
    {n : ℕ | complementaryBell n = c}.Finite := by
  rw [complementaryBell_fiber_eq_biUnion c]
  refine (Finset.range 12).finite_toSet.biUnion fun a ha ↦ ?_
  exact (finite_complementaryBell_residue_fiber (Finset.mem_range.mp ha) c).image _

/-- Extended-cardinality formulation $\#\{k \ge 0 : f(k) = c\} < \infty$ for every integer
$c \in \mathbb{Z}$. -/
theorem encard_complementaryBell_fiber_lt_top (c : ℤ) :
    {n : ℕ | complementaryBell n = c}.encard < ⊤ :=
  (finite_complementaryBell_fiber c).encard_lt_top

/-! ### 5. Uniform fiber bound, divergence $|f(n)| \to \infty$, and multi-point fiber witnesses -/

private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α) (t : α → Set β) :
    (⋃ a ∈ s, t a).encard ≤ ∑ a ∈ s, (t a).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

/-- **Uniform boundedness of complementary Bell fibers**: there exists a single constant
$B \in \mathbb{N}$ (explicitly the sum over $0 \le a < 12$ of the Strassmann degrees
$N(F_a - F_a(0))$) such that $\#\{n \in \mathbb{N} : f(n) = c\} \le B$ for every
$c \in \mathbb{Z}$. -/
theorem exists_uniform_bound_complementaryBell_fiber :
    ∃ B : ℕ, ∀ c : ℤ, {n : ℕ | complementaryBell n = c}.ncard ≤ B := by
  let boundOf : Fin 12 → ℕ := fun i ↦
    strassmannDeg
      (interpolatingSeries i.1 -
        algebraMap ℚ_[2] TateAlgebraTwo
          ((interpolatingSeries i.1 : PowerSeries ℚ_[2]).constantCoeff))
      (interpolatingSeries_sub_constantCoeff_ne_zero i.2)
  refine ⟨∑ i : Fin 12, boundOf i, fun c ↦ ?_⟩
  have hencard : {n : ℕ | complementaryBell n = c}.encard ≤
      ((∑ i : Fin 12, boundOf i : ℕ) : ℕ∞) := by
    rw [complementaryBell_fiber_eq_biUnion c]
    calc
      (⋃ a ∈ Finset.range 12,
          (fun m ↦ a + 12 * m) '' {m : ℕ | complementaryBell (a + 12 * m) = c}).encard
          ≤ ∑ a ∈ Finset.range 12,
              ((fun m ↦ a + 12 * m) '' {m : ℕ | complementaryBell (a + 12 * m) = c}).encard :=
            encard_biUnion_finset_le _ _
      _ = ∑ i : Fin 12,
            ((fun m ↦ i.1 + 12 * m) ''
              {m : ℕ | complementaryBell (i.1 + 12 * m) = c}).encard :=
            (Fin.sum_univ_eq_sum_range
              (fun a ↦ ((fun m ↦ a + 12 * m) ''
                {m : ℕ | complementaryBell (a + 12 * m) = c}).encard) 12).symm
      _ ≤ ∑ i : Fin 12, (boundOf i : ℕ∞) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have himg_le := Set.encard_image_le (fun m ↦ i.1 + 12 * m)
              {m : ℕ | complementaryBell (i.1 + 12 * m) = c}
            have hcast_eq :
                (((↑) : ℕ → ℤ_[2]) ''
                  {m : ℕ | complementaryBell (i.1 + 12 * m) = c}).encard =
                  {m : ℕ | complementaryBell (i.1 + 12 * m) = c}.encard :=
              natCast_padicIntTwo_injective.encard_image _
            have hsub :
                ((↑) : ℕ → ℤ_[2]) '' {m : ℕ | complementaryBell (i.1 + 12 * m) = c} ⊆
                  {y : ℤ_[2] | evalTateTwo (interpolatingSeries i.1) y = (c : ℚ_[2])} := by
              rintro _ ⟨m, hm, rfl⟩
              simpa using hm
            exact himg_le.trans <| hcast_eq ▸ (Set.encard_le_encard hsub).trans
              (encard_zeros_sub_algebraMap_le
                (interpolatingSeries_sub_constantCoeff_ne_zero i.2) (c : ℚ_[2]))
      _ = ((∑ i : Fin 12, boundOf i : ℕ) : ℕ∞) := by push_cast; rfl
  exact (Set.encard_le_coe_iff_finite_ncard_le.mp hencard).2

/-- The sequence $|f(n)|$ of absolute values of the complementary Bell numbers tends to $+\infty$
as $n \to \infty$. -/
theorem tendsto_abs_complementaryBell_atTop :
    Filter.Tendsto (fun n ↦ |complementaryBell n|) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let S : Finset ℤ :=
    (Finset.range (2 * b.natAbs + 1)).image (fun k : ℕ ↦ (k : ℤ) - (b.natAbs : ℤ))
  have hfin : (⋃ c ∈ S, {n : ℕ | complementaryBell n = c}).Finite :=
    S.finite_toSet.biUnion fun c _ ↦ finite_complementaryBell_fiber c
  refine ⟨hfin.toFinset.sup id + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have habs : |complementaryBell n| ≤ (b.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact (hlt.trans_le (le_abs_self b)).le
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  let k : ℕ := (complementaryBell n + (b.natAbs : ℤ)).natAbs
  have hk_range : k ∈ Finset.range (2 * b.natAbs + 1) := by
    rw [Finset.mem_range]
    omega
  have hcS : complementaryBell n ∈ S := by
    refine Finset.mem_image.mpr ⟨k, hk_range, ?_⟩
    omega
  have hn_mem : n ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
    exact ⟨complementaryBell n, hcS, rfl⟩
  have hn_le : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hn_mem
  omega

/-- Natural-number absolute value formulation: `(complementaryBell n).natAbs` tends to $+\infty$ as
$n \to \infty$. -/
theorem tendsto_natAbs_complementaryBell_atTop :
    Filter.Tendsto (fun n ↦ (complementaryBell n).natAbs) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_abs_complementaryBell_atTop (k : ℤ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle := hN n hn
  rw [← Int.natCast_natAbs] at hle
  exact Nat.cast_le.mp hle

/-- Concrete multi-point and zero fiber witnesses for the complementary Bell numbers:
- $f(0) = f(3) = f(4) = 1$, so $\#\{n \in \mathbb{N} : f(n) = 1\} \ge 3$;
- $f(6) = f(7) = -9$, so $\#\{n \in \mathbb{N} : f(n) = -9\} \ge 2$;
- $f(2) = 0$, so $\#\{n \in \mathbb{N} : f(n) = 0\} \ge 1$. -/
theorem complementaryBell_multi_fiber_witnesses :
    ({0, 3, 4} : Set ℕ) ⊆ {n : ℕ | complementaryBell n = 1} ∧
      3 ≤ {n : ℕ | complementaryBell n = 1}.ncard ∧
      ({6, 7} : Set ℕ) ⊆ {n : ℕ | complementaryBell n = -9} ∧
      2 ≤ {n : ℕ | complementaryBell n = -9}.ncard ∧
      complementaryBell 2 = 0 ∧
      1 ≤ {n : ℕ | complementaryBell n = 0}.ncard := by
  have h3 : complementaryBell 3 = 1 := by
    simpa using congrArg (fun l ↦ (l.drop 3).headD 0) complementaryBell_first_twelve
  have h4 : complementaryBell 4 = 1 := by
    simpa using congrArg (fun l ↦ (l.drop 4).headD 0) complementaryBell_first_twelve
  have h6 : complementaryBell 6 = -9 := by
    simpa using congrArg (fun l ↦ (l.drop 6).headD 0) complementaryBell_first_twelve
  have h7 : complementaryBell 7 = -9 := by
    simpa using congrArg (fun l ↦ (l.drop 7).headD 0) complementaryBell_first_twelve
  have hsub1 : ({0, 3, 4} : Set ℕ) ⊆ {n : ℕ | complementaryBell n = 1} := by
    rintro n (rfl | rfl | rfl)
    · exact complementaryBell_zero
    · exact h3
    · exact h4
  have hcard1 : 3 ≤ {n : ℕ | complementaryBell n = 1}.ncard := by
    have hc : ({0, 3, 4} : Set ℕ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    rw [← hc]
    exact Set.ncard_le_ncard hsub1 (finite_complementaryBell_fiber 1)
  have hsub9 : ({6, 7} : Set ℕ) ⊆ {n : ℕ | complementaryBell n = -9} := by
    rintro n (rfl | rfl)
    · exact h6
    · exact h7
  have hcard9 : 2 ≤ {n : ℕ | complementaryBell n = -9}.ncard := by
    have hc : ({6, 7} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
    rw [← hc]
    exact Set.ncard_le_ncard hsub9 (finite_complementaryBell_fiber (-9))
  have hsub0 : ({2} : Set ℕ) ⊆ {n : ℕ | complementaryBell n = 0} := by
    rintro n rfl
    exact complementaryBell_two
  have hcard0 : 1 ≤ {n : ℕ | complementaryBell n = 0}.ncard := by
    have hc : ({2} : Set ℕ).ncard = 1 := Set.ncard_singleton 2
    rw [← hc]
    exact Set.ncard_le_ncard hsub0 (finite_complementaryBell_fiber 0)
  exact ⟨hsub1, hcard1, hsub9, hcard9, complementaryBell_two, hcard0⟩

end Papers.arxiv_2608_00575
